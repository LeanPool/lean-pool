/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Positive vague convergence

Let `X` be a locally compact, second-countable metric space with its Borel σ-algebra, and let
`m j → μ` vaguely, that is `∫ φ ∂(m j) → ∫ φ ∂μ` for every `φ ∈ C_c(X, ℝ)`. Testing against
Urysohn cutoffs, this file proves:

* `PLaplace.Radon.compact_limsup_of_vague`: `limsup_j m j K ≤ μ K` for compact `K`;
* `PLaplace.Radon.open_le_liminf_of_vague`: `μ O ≤ liminf_j m j O` for open `O`;
* `PLaplace.Radon.compact_bound_of_vague`: `sup_j m j K < ∞` for compact `K`;
* `PLaplace.Radon.tight_of_vague_mass`: finite measures whose masses also converge are uniformly
  tight;
* `PLaplace.Radon.narrow_of_vague_mass`: along any nontrivial filter, vague convergence and
  convergence of the masses of finite measures give narrow convergence.

Locally finite measures on `X` are regular, by the Mathlib instance
`MeasureTheory.Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`; this supplies the
inner approximations by compact sets used below.
-/

public section

open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace PLaplace.Radon

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

section R5_helpers

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
/-- A compactly supported Urysohn cutoff: equal to `1` on `K`, supported in `V`, valued in
`[0, 1]`. -/
theorem R5_exists_cutoff {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ g : C_c(X, ℝ), Set.EqOn g 1 K ∧ tsupport g ⊆ V ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 1 := by
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
  exact ⟨⟨f, hasCompactSupport_def.mpr hf2⟩, hf1, hf3, fun x => hf4 x⟩

/-- A nonnegative compactly supported cutoff equal to `1` on `K` dominates the mass of `K`. -/
theorem R5_measure_le_integral (ν : Measure X) [IsLocallyFiniteMeasure ν] (g : C_c(X, ℝ))
    {K : Set X} (hgK : Set.EqOn g 1 K) (hg0 : ∀ x, 0 ≤ g x) :
    ν K ≤ ENNReal.ofReal (∫ x, g x ∂ν) :=
  (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).measure_le_integral
    (Eventually.of_forall hg0) (fun _ hx => (hgK hx).symm.le)

/-- A cutoff valued in `[0, 1]` and supported in the measurable set `V` is dominated by the mass
of `V`. -/
theorem R5_integral_le_measure (ν : Measure X) [IsLocallyFiniteMeasure ν] (g : C_c(X, ℝ))
    {V : Set X} (hV : MeasurableSet V) (hgV : tsupport g ⊆ V) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ENNReal.ofReal (∫ x, g x ∂ν) ≤ ν V := by
  have hgi : Integrable (fun x => g x) ν :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun x => (hg x).1),
    ← lintegral_indicator_one hV]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ V
  · simpa [hx] using (hg x).2
  · have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hgV h)
    simp [hx, this]

omit [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- The mass of a finite measure, as a real number. -/
theorem R5_mass_real (ν : FiniteMeasure X) : (ν.mass : ℝ) = (ν : Measure X).real Set.univ := by
  rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

/-- Outside the support of a cutoff valued in `[0, 1]`, a finite measure has at most the mass
missed by the cutoff. -/
theorem R5_tail_le (ν : Measure X) [IsFiniteMeasure ν] (g : C_c(X, ℝ))
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ν.real (tsupport g)ᶜ ≤ ν.real Set.univ - ∫ x, g x ∂ν := by
  have hs : MeasurableSet (tsupport g) := (isClosed_tsupport _).measurableSet
  have h1 : ∫ x, g x ∂ν ≤ ν.real (tsupport g) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
      (R5_integral_le_measure ν g hs subset_rfl hg)
  rw [measureReal_compl hs]
  linarith

/-- For a finite measure, some cutoff valued in `[0, 1]` misses less than `ε` of the mass. -/
theorem R5_exists_cutoff_tail (ν : Measure X) [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(X, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ ν.real Set.univ - ∫ x, g x ∂ν < ε := by
  obtain ⟨K, -, hK, hKε⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := ν)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨g, hgK, -, hg⟩ := R5_exists_cutoff hK isOpen_univ (Set.subset_univ K)
  refine ⟨g, hg, ?_⟩
  have h1 : ν.real K ≤ ∫ x, g x ∂ν :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun x => (hg x).1)
      (R5_measure_le_integral ν g hgK fun x => (hg x).1)
  have h2 : ν.real Kᶜ < ε := by
    rw [Set.compl_eq_univ_sdiff]
    exact ENNReal.toReal_lt_of_lt_ofReal hKε
  rw [measureReal_compl hK.measurableSet] at h2
  linarith

omit [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Vague convergence and convergence of the masses give convergence of the mass missed by a
cutoff. -/
theorem R5_tendsto_tail {ι : Type*} {l : Filter ι} {m : ι → FiniteMeasure X}
    {μ : FiniteMeasure X}
    (h : ∀ φ : C_c(X, ℝ),
      Tendsto (fun i => ∫ x, φ x ∂(m i : Measure X)) l (𝓝 (∫ x, φ x ∂(μ : Measure X))))
    (hm : Tendsto (fun i => (m i).mass) l (𝓝 μ.mass)) (g : C_c(X, ℝ)) :
    Tendsto (fun i => (m i : Measure X).real Set.univ - ∫ x, g x ∂(m i : Measure X)) l
      (𝓝 ((μ : Measure X).real Set.univ - ∫ x, g x ∂(μ : Measure X))) := by
  have hm' : Tendsto (fun i => ((m i).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hm
  simp only [R5_mass_real] at hm'
  exact hm'.sub (h g)

/-- Cutting a bounded continuous function off by `g` changes its integral by at most `‖f‖` times
the mass missed by `g`. -/
theorem R5_split (ν : Measure X) [IsFiniteMeasure ν] (f : BoundedContinuousFunction X ℝ)
    (g : C_c(X, ℝ))
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∫ x, f x ∂ν - ∫ x, f x * g x ∂ν| ≤ ‖f‖ * (ν.real Set.univ - ∫ x, g x ∂ν) := by
  have hfi : Integrable (fun x => f x) ν := f.integrable ν
  have hgi : Integrable (fun x => g x) ν :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfgi : Integrable (fun x => f x * g x) ν :=
    hgi.bdd_mul f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => f.norm_coe_le_norm x)
  rw [← integral_sub hfi hfgi]
  calc |∫ x, f x - f x * g x ∂ν| ≤ ∫ x, ‖f‖ * (1 - g x) ∂ν := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (((integrable_const _).sub hgi).const_mul _)
          (Eventually.of_forall fun x => ?_)
        have h1 : 0 ≤ 1 - g x := by linarith [(hg x).2]
        rw [Real.norm_eq_abs, show f x - f x * g x = f x * (1 - g x) by ring, abs_mul,
          abs_of_nonneg h1]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) h1
    _ = ‖f‖ * (ν.real Set.univ - ∫ x, g x ∂ν) := by
        rw [integral_const_mul, integral_sub (integrable_const _) hgi, integral_const,
          smul_eq_mul, mul_one]

end R5_helpers

/-- Vague convergence of locally finite positive measures: the mass of a compact set is upper
semicontinuous. -/
theorem compact_limsup_of_vague {m : ℕ → Measure X} {μ : Measure X}
    [∀ j, IsLocallyFiniteMeasure (m j)] [IsLocallyFiniteMeasure μ]
    (h : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(m j)) atTop (𝓝 (∫ x, φ x ∂μ)))
    {K : Set X} (hK : IsCompact K) :
    atTop.limsup (fun j => m j K) ≤ μ K := by
  rw [hK.measure_eq_biInf_integral_hasCompactSupport μ]
  simp only [le_iInf_iff]
  intro f hfc hfs hfK hf0
  let g : C_c(X, ℝ) := ⟨⟨f, hfc⟩, hfs⟩
  have hlim : Tendsto (fun j => ENNReal.ofReal (∫ x, g x ∂(m j))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h g)
  calc atTop.limsup (fun j => m j K)
      ≤ atTop.limsup (fun j => ENNReal.ofReal (∫ x, g x ∂(m j))) :=
        limsup_le_limsup (Eventually.of_forall fun j =>
          R5_measure_le_integral (m j) g hfK fun x => hf0 x)
    _ = ENNReal.ofReal (∫ x, f x ∂μ) := hlim.limsup_eq

/-- Vague convergence of locally finite positive measures: the mass of an open set is lower
semicontinuous. -/
theorem open_le_liminf_of_vague {m : ℕ → Measure X} {μ : Measure X}
    [∀ j, IsLocallyFiniteMeasure (m j)] [IsLocallyFiniteMeasure μ]
    (h : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(m j)) atTop
      (𝓝 (∫ x, φ x ∂μ))) {O : Set X} (hO : IsOpen O) :
    μ O ≤ atTop.liminf (fun j => m j O) := by
  rw [hO.measure_eq_iSup_isCompact μ]
  refine iSup₂_le fun K hKO => iSup_le fun hK => ?_
  obtain ⟨g, hgK, hgO, hg⟩ := R5_exists_cutoff hK hO hKO
  have hlim : Tendsto (fun j => ENNReal.ofReal (∫ x, g x ∂(m j))) atTop
      (𝓝 (ENNReal.ofReal (∫ x, g x ∂μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h g)
  calc μ K ≤ ENNReal.ofReal (∫ x, g x ∂μ) := R5_measure_le_integral μ g hgK fun x => (hg x).1
    _ = atTop.liminf (fun j => ENNReal.ofReal (∫ x, g x ∂(m j))) := hlim.liminf_eq.symm
    _ ≤ atTop.liminf (fun j => m j O) := liminf_le_liminf (Eventually.of_forall fun j =>
          R5_integral_le_measure (m j) g hO.measurableSet hgO hg)

/-- A vaguely convergent sequence of locally finite positive measures has, on each compact set,
a mass bound uniform over all indices. -/
theorem compact_bound_of_vague {m : ℕ → Measure X} {μ : Measure X}
    [∀ j, IsLocallyFiniteMeasure (m j)] [IsLocallyFiniteMeasure μ]
    (h : ∀ φ : C_c(X, ℝ), Tendsto (fun j => ∫ x, φ x ∂(m j)) atTop (𝓝 (∫ x, φ x ∂μ)))
    {K : Set X} (hK : IsCompact K) :
    ∃ M : NNReal, ∀ j, m j K ≤ (M : ENNReal) := by
  obtain ⟨g, hgK, -, hg⟩ := R5_exists_cutoff hK isOpen_univ (Set.subset_univ K)
  obtain ⟨B, hB⟩ := (h g).bddAbove_range
  refine ⟨B.toNNReal, fun j => ?_⟩
  calc m j K ≤ ENNReal.ofReal (∫ x, g x ∂(m j)) :=
        R5_measure_le_integral (m j) g hgK fun x => (hg x).1
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hB ⟨j, rfl⟩)
    _ = (B.toNNReal : ENNReal) := rfl

/-- Finite positive measures converging vaguely, with masses converging to the limit mass, are
uniformly tight over all indices. -/
theorem tight_of_vague_mass {m : ℕ → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : ∀ φ : C_c(X, ℝ),
      Tendsto (fun j => ∫ x, φ x ∂(m j : Measure X)) atTop (𝓝 (∫ x, φ x ∂(μ : Measure X))))
    (hm : Tendsto (fun j => (m j).mass) atTop (𝓝 μ.mass)) :
    ∀ ε : NNReal, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ j, (m j : Measure X) Kᶜ ≤ (ε : ENNReal) := by
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  obtain ⟨g, hg, hgμ⟩ := R5_exists_cutoff_tail (μ : Measure X) hε'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((R5_tendsto_tail h hm g).eventually (gt_mem_nhds hgμ))
  have hK : ∀ j, ∃ K : Set X, IsCompact K ∧ (m j : Measure X) Kᶜ ≤ ε := fun j => by
    obtain ⟨K, -, hK, hKε⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
      (μ := (m j : Measure X)) (measure_ne_top _ _) (ENNReal.coe_ne_zero.mpr hε.ne')
    exact ⟨K, hK, by rw [Set.compl_eq_univ_sdiff]; exact hKε.le⟩
  choose K hKc hKε using hK
  refine ⟨tsupport g ∪ ⋃ j ∈ Finset.range N, K j,
    g.hasCompactSupport.isCompact.union ((Finset.range N).isCompact_biUnion fun j _ => hKc j),
    fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · refine (measure_mono (Set.compl_subset_compl.mpr fun x hx => ?_)).trans (hKε j)
    exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩)
  · refine (measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)).trans ?_
    have h1 := R5_tail_le (m j : Measure X) g hg
    have h2 := hN j hj
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2.le)

/-- Along a nontrivial filter, vague convergence and convergence of the masses of finite positive
measures give narrow convergence. -/
theorem narrow_of_vague_mass {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : ∀ φ : C_c(X, ℝ),
      Tendsto (fun i => ∫ x, φ x ∂(m i : Measure X)) l (𝓝 (∫ x, φ x ∂(μ : Measure X))))
    (hm : Tendsto (fun i => (m i).mass) l (𝓝 μ.mass)) :
    Tendsto m l (𝓝 μ) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < 3 * (‖f‖ + 1) := by positivity
  have hδ : 0 < ε / (3 * (‖f‖ + 1)) := div_pos hε hC
  set δ := ε / (3 * (‖f‖ + 1)) with hδ_def
  have hδε : 3 * (‖f‖ * δ) + 3 * δ = ε := by
    rw [hδ_def]
    field_simp
  obtain ⟨g, hg, hgμ⟩ := R5_exists_cutoff_tail (μ : Measure X) hδ
  let fg : C_c(X, ℝ) :=
    ⟨⟨fun x => f x * g x, f.continuous.mul g.continuous⟩, g.hasCompactSupport.mul_left⟩
  have hev := (Metric.tendsto_nhds.mp (h fg) δ hδ).and
    ((R5_tendsto_tail h hm g).eventually (gt_mem_nhds hgμ))
  filter_upwards [hev] with i hi
  obtain ⟨h1, h2⟩ := hi
  rw [Real.dist_eq] at h1 ⊢
  have e1 := R5_split (m i : Measure X) f g hg
  have e2 := R5_split (μ : Measure X) f g hg
  have c1 := mul_le_mul_of_nonneg_left h2.le (norm_nonneg f)
  have c2 := mul_le_mul_of_nonneg_left hgμ.le (norm_nonneg f)
  change |∫ x, f x * g x ∂(m i : Measure X) - ∫ x, f x * g x ∂(μ : Measure X)| < δ at h1
  rw [abs_le] at e1 e2
  rw [abs_lt] at h1 ⊢
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  obtain ⟨h1a, h1b⟩ := h1
  constructor <;> linarith

end PLaplace.Radon

end
