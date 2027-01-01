/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Positive
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Vague subsequences of locally finite signed Radon measures

`PLaplace.Radon.exists_subseq_vague`: a sequence of locally finite signed Radon measures
(`LocalSigned X`) whose variations are uniformly bounded on each compact set has a strictly
increasing subsequence converging vaguely, against every `φ ∈ C_c(X, ℝ)`, to some
`t: LocalSigned X`, with `t.neg = 0` when every input has zero negative part.

Route. `K2_approx` builds countably many tests `χₙ * gₘ` (cutoffs `χₙ` of a compact exhaustion
times a dense sequence `gₘ` of `C(X, ℝ)` in the compact-open topology) approximating every test in
the sup norm with supports in a common compact set. `K2_exists_subseq_pos` extracts, by sequential
compactness of a product of intervals, a subsequence along which all these integrals converge,
extends the convergence to every test by a Cauchy argument, and represents the limit functional by
`RealRMK.rieszMeasure` (via `PLaplace.Radon.riesz_integral`). Applied to the positive and then the
negative parts, it gives limits `P, N`; `K2_jordan` replaces them by the mutually singular pair
`(ρ.withDensity (a - b), ρ.withDensity (b - a))`, with `a, b` the Radon–Nikodym derivatives of
`P, N` with respect to `ρ = P + N`, which has the same action on `C_c(X, ℝ)`. When all negative
parts vanish, `N = 0` by `PLaplace.Radon.pos_ext_cc`.
-/

public section

section K2Helpers

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- A function bounded by `c` and vanishing off a set `K` of finite measure has integral at most
`c * μ K` in absolute value. -/
theorem K2_abs_integral_le (μ : Measure X) {K : Set X} (hK : μ K < ⊤) {f : X → ℝ} {c : ℝ}
    (hf : ∀ x, |f x| ≤ c) (h0 : ∀ x ∉ K, f x = 0) : |∫ x, f x ∂μ| ≤ c * μ.real K := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := f) hK
    (fun x _ => by simpa [Real.norm_eq_abs] using hf x)
  rwa [Real.norm_eq_abs] at this

omit [MeasurableSpace X] [BorelSpace X] in
/-- A countable family of tests approximating, in the sup norm and with supports in a common
compact set, every test in `C_c(X, ℝ)`. -/
theorem K2_approx : ∃ ψ : ℕ × ℕ → C_c(X, ℝ), ∀ φ : C_c(X, ℝ), ∃ K : Set X, IsCompact K ∧
    ∀ ε > 0, ∃ i, (∀ x, |φ x - ψ i x| ≤ ε) ∧ ∀ x ∉ K, φ x - ψ i x = 0 := by
  classical
  let E := CompactExhaustion.choice X
  have hcut : ∀ n, ∃ χ : C(X, ℝ), tsupport χ ⊆ interior (E (n + 1)) ∧ EqOn χ 1 (E n) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun n =>
    exists_tsupport_one_of_isOpen_isClosed isOpen_interior
      ((E.isCompact (n + 1)).closure_of_subset interior_subset) (E.isCompact n).isClosed
      (E.subset_interior_succ n)
  choose χ hχs hχ1 hχI using hcut
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    (E.isCompact (n + 1)).of_isClosed_subset (isClosed_tsupport _)
      ((hχs n).trans interior_subset)
  have hχ0 : ∀ n, ∀ x ∉ E (n + 1), χ n x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hχs n h))
  let g := TopologicalSpace.denseSeq C(X, ℝ)
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq C(X, ℝ)
  let ψ : ℕ × ℕ → C_c(X, ℝ) := fun i => ⟨χ i.1 * g i.2, (hχc i.1).mul_right⟩
  refine ⟨ψ, fun φ => ?_⟩
  obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact φ.hasCompactSupport
  refine ⟨E (n + 1), E.isCompact (n + 1), fun ε hε => ?_⟩
  have hev : ∀ᶠ f in 𝓝 φ.toContinuousMap, ∀ x ∈ E (n + 1), dist (φ x) (f x) < ε := by
    have := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (tendsto_id (x := 𝓝 φ.toContinuousMap)) _ (E.isCompact (n + 1))
    exact Metric.tendstoUniformlyOn_iff.mp this ε hε
  obtain ⟨f, hf, m, rfl⟩ := mem_closure_iff_nhds.mp (hg φ.toContinuousMap) _ hev
  have hφχ : ∀ x, φ x = χ n x * φ x := by
    intro x
    by_cases hx : x ∈ E n
    · rw [hχ1 n hx]; simp
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hn h)]; simp
  have hid : ∀ x, φ x - ψ (n, m) x = χ n x * (φ x - g m x) := by
    intro x
    change φ x - χ n x * g m x = _
    rw [mul_sub, ← hφχ]
  refine ⟨(n, m), fun x => ?_, fun x hx => ?_⟩
  · rw [hid, abs_mul]
    by_cases hx : x ∈ E (n + 1)
    · have h1 : |χ n x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hχI n x).1, (hχI n x).2]
      have h2 : |φ x - g m x| ≤ ε := by
        have := hf x hx
        rw [Real.dist_eq] at this
        exact this.le
      calc |χ n x| * |φ x - g m x| ≤ 1 * ε :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = ε := one_mul ε
    · rw [hχ0 n x hx]; simp [hε.le]
  · rw [hid, hχ0 n x hx, zero_mul]

/-- Vague compactness for positive measures: a sequence of locally finite measures with uniformly
bounded masses on compact sets has a subsequence converging vaguely to a regular measure. -/
theorem K2_exists_subseq_pos (μ : ℕ → Measure X) [∀ j, IsLocallyFiniteMeasure (μ j)]
    (hK : ∀ K : Set X, IsCompact K → ∃ M : NNReal, ∀ j, μ j K ≤ (M : ENNReal)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ P : Measure X, P.Regular ∧
      ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂μ (k j)) atTop (𝓝 (∫ x, φ x ∂P)) := by
  obtain ⟨ψ, hψ⟩ := K2_approx (X := X)
  have hreal : ∀ {K : Set X} {M : NNReal} {j : ℕ}, μ j K ≤ (M : ENNReal) →
      (μ j).real K ≤ (M : ℝ) := fun h => by
    rw [measureReal_def]; exact ENNReal.toReal_le_coe_of_le_coe h
  have hbdd : ∀ φ : C_c(X, ℝ), ∃ B : ℝ, ∀ j, |∫ x, φ x ∂μ j| ≤ B := by
    intro φ
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨M, hM⟩ := hK _ φ.hasCompactSupport
    refine ⟨max C 0 * M, fun j => ?_⟩
    calc |∫ x, φ x ∂μ j| ≤ max C 0 * (μ j).real (tsupport φ) :=
          K2_abs_integral_le _ ((hM j).trans_lt ENNReal.coe_lt_top)
            (fun x => (by simpa [Real.norm_eq_abs] using hC x : |φ x| ≤ C).trans
              (le_max_left _ _))
            (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      _ ≤ max C 0 * M := mul_le_mul_of_nonneg_left (hreal (hM j)) (le_max_right _ _)
  choose B hB using fun i => hbdd (ψ i)
  let I : ℕ → (ℕ × ℕ → ℝ) := fun j i => ∫ x, ψ i x ∂μ j
  have hIs : ∀ j, I j ∈ Set.pi univ (fun i => Icc (-B i) (B i)) := fun j i _ =>
    abs_le.mp (hB i j)
  obtain ⟨L, -, k, hk, hkL⟩ := (isCompact_univ_pi (fun i => isCompact_Icc)).tendsto_subseq hIs
  have hconv : ∀ i, Tendsto (fun j => ∫ x, ψ i x ∂μ (k j)) atTop (𝓝 (L i)) :=
    tendsto_pi_nhds.mp hkL
  have hcauchy : ∀ φ : C_c(X, ℝ), CauchySeq (fun j => ∫ x, φ x ∂μ (k j)) := by
    intro φ
    obtain ⟨K, hKc, hφK⟩ := hψ φ
    obtain ⟨M, hM⟩ := hK K hKc
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hδ : 0 < ε / (4 * ((M : ℝ) + 1)) := by positivity
    obtain ⟨i, hi1, hi2⟩ := hφK _ hδ
    have hclose : ∀ j, |(∫ x, φ x ∂μ j) - ∫ x, ψ i x ∂μ j| ≤ ε / 4 := by
      intro j
      rw [← integral_sub φ.integrable (ψ i).integrable]
      calc |∫ x, (φ x - ψ i x) ∂μ j| ≤ ε / (4 * ((M : ℝ) + 1)) * (μ j).real K :=
            K2_abs_integral_le _ ((hM j).trans_lt ENNReal.coe_lt_top) hi1 hi2
        _ ≤ ε / (4 * ((M : ℝ) + 1)) * ((M : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left ((hreal (hM j)).trans (by linarith)) hδ.le
        _ = ε / 4 := by field_simp
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (hconv i).cauchySeq (ε / 4) (by positivity)
    refine ⟨N, fun j hj => ?_⟩
    have h1 := abs_le.mp (hclose (k j))
    have h2 := abs_le.mp (hclose (k N))
    have h3 := hN j hj
    rw [Real.dist_eq] at h3 ⊢
    have h3' := abs_lt.mp h3
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  choose Λ hΛ using fun φ => cauchySeq_tendsto_of_complete (hcauchy φ)
  let T : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := Λ
      map_add' := fun φ₁ φ₂ => by
        refine tendsto_nhds_unique (hΛ (φ₁ + φ₂)) (((hΛ φ₁).add (hΛ φ₂)).congr fun j => ?_)
        rw [← integral_add φ₁.integrable φ₂.integrable]
        rfl
      map_smul' := fun c φ => by
        refine tendsto_nhds_unique (hΛ (c • φ)) (((hΛ φ).const_mul c).congr fun j => ?_)
        rw [← integral_const_mul]
        rfl }
  let T' : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ T fun φ hφ =>
    ge_of_tendsto' (hΛ φ) fun j => integral_nonneg fun x => hφ x
  refine ⟨k, hk, RealRMK.rieszMeasure T', inferInstance, fun φ => ?_⟩
  rw [riesz_integral]
  exact hΛ φ

/-- Two locally finite measures `P, N` give a locally finite signed Radon measure with the same
action on `C_c(X, ℝ)` as `P - N`, whose negative part vanishes when `N` does. The parts are the
positive and negative parts of the density of `P - N` with respect to `P + N`. -/
theorem K2_jordan (P N : Measure X) [IsLocallyFiniteMeasure P] [IsLocallyFiniteMeasure N] :
    ∃ t : LocalSigned X, (∀ φ : C_c(X, ℝ),
      (∫ x, φ x ∂t.pos) - ∫ x, φ x ∂t.neg = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) ∧
      (N = 0 → t.neg = 0) := by
  set ρ := P + N with hρ
  set a := P.rnDeriv ρ
  set b := N.rnDeriv ρ
  have ha : Measurable a := Measure.measurable_rnDeriv _ _
  have hb : Measurable b := Measure.measurable_rnDeriv _ _
  have hPa : ρ.withDensity a = P := Measure.withDensity_rnDeriv_eq _ _ fun s hs => by
    rw [hρ, add_apply] at hs; exact (add_eq_zero.mp hs).1
  have hNb : ρ.withDensity b = N := Measure.withDensity_rnDeriv_eq _ _ fun s hs => by
    rw [hρ, add_apply] at hs; exact (add_eq_zero.mp hs).2
  have hpos_le : ρ.withDensity (fun x => a x - b x) ≤ P :=
    hPa ▸ withDensity_mono (Eventually.of_forall fun x => tsub_le_self)
  have hneg_le : ρ.withDensity (fun x => b x - a x) ≤ N :=
    hNb ▸ withDensity_mono (Eventually.of_forall fun x => tsub_le_self)
  have hS : MeasurableSet {x | a x ≤ b x} := measurableSet_le ha hb
  have hsing : ρ.withDensity (fun x => a x - b x) ⟂ₘ ρ.withDensity (fun x => b x - a x) := by
    refine ⟨{x | a x ≤ b x}, hS, ?_, ?_⟩
    · rw [withDensity_apply _ hS, setLIntegral_congr_fun hS (g := fun _ => 0)
        (fun x hx => tsub_eq_zero_of_le hx)]
      simp
    · rw [withDensity_apply _ hS.compl, setLIntegral_congr_fun hS.compl (g := fun _ => 0)
        (fun x hx => tsub_eq_zero_of_le (le_of_lt (not_le.mp hx)))]
      simp
  have hsum : ρ.withDensity (fun x => a x - b x) + N =
      ρ.withDensity (fun x => b x - a x) + P := by
    rw [← hPa, ← hNb, ← withDensity_add_right _ hb, ← withDensity_add_right _ ha]
    congr 1
    funext x
    simp only [Pi.add_apply]
    rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]
  have : IsLocallyFiniteMeasure (ρ.withDensity (fun x => a x - b x)) :=
    Measure.isLocallyFiniteMeasure_of_le hpos_le
  have : IsLocallyFiniteMeasure (ρ.withDensity (fun x => b x - a x)) :=
    Measure.isLocallyFiniteMeasure_of_le hneg_le
  refine ⟨⟨ρ.withDensity (fun x => a x - b x), ρ.withDensity (fun x => b x - a x),
    inferInstance, inferInstance, hsing⟩, fun φ => ?_, fun hN => ?_⟩
  · have h : ∫ x, φ x ∂(ρ.withDensity (fun x => a x - b x) + N) =
        ∫ x, φ x ∂(ρ.withDensity (fun x => b x - a x) + P) := by rw [hsum]
    rw [integral_add_measure φ.integrable φ.integrable,
      integral_add_measure φ.integrable φ.integrable] at h
    change (∫ x, φ x ∂ρ.withDensity (fun x => a x - b x)) -
      ∫ x, φ x ∂ρ.withDensity (fun x => b x - a x) = _
    linarith
  · change ρ.withDensity (fun x => b x - a x) = 0
    rw [hN] at hneg_le
    exact Measure.nonpos_iff_eq_zero'.mp hneg_le

end PLaplace.Radon

end K2Helpers

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- A sequence of locally finite signed Radon measures whose variations are uniformly bounded on
each compact set has a strictly increasing subsequence converging vaguely (on `C_c(X, ℝ)`) to a
locally finite signed Radon measure, which is positive if all inputs are. -/
theorem exists_subseq_vague (s : ℕ → LocalSigned X)
    (hK : ∀ K : Set X, IsCompact K →
      ∃ M : NNReal, ∀ j, (s j).pos K + (s j).neg K ≤ (M : ENNReal)) :
    ∃ (k : ℕ → ℕ) (t : LocalSigned X), StrictMono k ∧
      (∀ φ : C_c(X, ℝ), Tendsto
        (fun j => (∫ x, φ x ∂(s (k j)).pos) - ∫ x, φ x ∂(s (k j)).neg) atTop
        (𝓝 ((∫ x, φ x ∂t.pos) - ∫ x, φ x ∂t.neg))) ∧
      ((∀ j, (s j).neg = 0) → t.neg = 0) := by
  have hKp : ∀ K : Set X, IsCompact K → ∃ M : NNReal, ∀ j, (s j).pos K ≤ (M : ENNReal) :=
    fun K hK' => (hK K hK').imp fun M hM j => le_self_add.trans (hM j)
  have hKn : ∀ K : Set X, IsCompact K → ∃ M : NNReal, ∀ j, (s j).neg K ≤ (M : ENNReal) :=
    fun K hK' => (hK K hK').imp fun M hM j => le_add_self.trans (hM j)
  have : ∀ j, IsLocallyFiniteMeasure (s j).pos := fun j => (s j).pos_lf
  have : ∀ j, IsLocallyFiniteMeasure (s j).neg := fun j => (s j).neg_lf
  obtain ⟨k₁, hk₁, P, hPr, hP⟩ := K2_exists_subseq_pos (fun j => (s j).pos) hKp
  obtain ⟨k₂, hk₂, N, hNr, hN⟩ := K2_exists_subseq_pos (fun j => (s (k₁ j)).neg)
    fun K hK' => (hKn K hK').imp fun M hM j => hM (k₁ j)
  obtain ⟨t, ht, ht0⟩ := K2_jordan P N
  refine ⟨k₁ ∘ k₂, t, hk₁.comp hk₂, fun φ => ?_, fun h0 => ht0 ?_⟩
  · rw [ht φ]
    exact ((hP φ).comp hk₂.tendsto_atTop).sub (hN φ)
  · apply pos_ext_cc
    intro φ
    have h : Tendsto (fun j => ∫ x, φ x ∂(s (k₁ (k₂ j))).neg) atTop (𝓝 0) := by
      simp [h0]
    rw [integral_zero_measure]
    exact tendsto_nhds_unique (hN φ) h

end PLaplace.Radon

end
