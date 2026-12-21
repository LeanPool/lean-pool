/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.Atomless
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepToRbm.TasepGrid
import LeanPool.KPZDirectedLandscape.TASEP.Law.Mass
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The low-density limit of TASEP gap probabilities (packet PK4d, M2a)

`tasepGapTendstoRbm` proves `TasepGapTendstoRbm` (NQR (1.2)). For a fixed coarse grid the array of
rescaled Poisson increments converges in law to the array of Brownian increments; the grid
recursion is continuous in the array, approximates both sides, and the limit law has no atoms.
-/

public section

open MeasureTheory ProbabilityTheory Filter KPZDirectedLandscape
open scoped NNReal ENNReal BigOperators Topology

namespace KPZIdentification.RBM.TasepToRbm

open KPZIdentification.RBM.TasepLimit

universe u

/-- Joint convergence of the increments over a fixed coarse grid. -/
private theorem tendsto_pi_scaledPoissonLaw (ι : Type*) [Fintype ι] (h : ℝ≥0) :
    Tendsto (β := ProbabilityMeasure (ι → ℝ))
      (fun κ : ℕ => ⟨Measure.pi fun _ => scaledPoissonLaw h κ, inferInstance⟩) atTop
      (𝓝 ⟨Measure.pi fun _ => gaussianReal 0 h, inferInstance⟩) := by
  have h1 := (ProbabilityMeasure.continuous_pi (ι := ι) (α := fun _ => ℝ)).tendsto
    (fun _ => ⟨gaussianReal 0 h, inferInstance⟩)
  exact h1.comp (tendsto_pi_nhds.mpr fun _ => tendsto_scaledPoissonLaw h)

private theorem eventually_closed_le {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {ν : ℕ → ProbabilityMeasure E}
    {ν₀ : ProbabilityMeasure E} (hν : Tendsto ν atTop (𝓝 ν₀)) {F : Set E} (hF : IsClosed F)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ κ in atTop, (ν κ : Measure E).real F ≤ (ν₀ : Measure E).real F + η := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hF
  have h2 : (ν₀ : Measure E) F < (ν₀ : Measure E) F + ENNReal.ofReal η :=
    ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hη).ne'
  filter_upwards [eventually_lt_of_limsup_lt (h1.trans_lt h2)] with κ hκ
  have h3 := ENNReal.toReal_mono (by finiteness) hκ.le
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hη.le] at h3

private theorem eventually_open_ge {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {ν : ℕ → ProbabilityMeasure E}
    {ν₀ : ProbabilityMeasure E} (hν : Tendsto ν atTop (𝓝 ν₀)) {G : Set E} (hG : IsOpen G)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ κ in atTop, (ν₀ : Measure E).real G ≤ (ν κ : Measure E).real G + η := by
  filter_upwards [eventually_closed_le hν hG.isClosed_compl hη] with κ hκ
  rw [probReal_compl_eq_one_sub hG.measurableSet, probReal_compl_eq_one_sub hG.measurableSet] at hκ
  linarith

/-- The grid approximation of Brownian last passage, in probability. -/
private theorem eventually_measureReal_grid_error_le {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℤ → Ω → C(ℝ, ℝ)}
    (hW : ∀ j, PathLaws.IsTwoSidedBrownianReal (W j) μ) {X0 : ℕ → ℝ}
    (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i) {t : ℝ≥0} (ht : 0 < t) {N : ℕ} (n : Fin N)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, μ.real {ω | δ ≤ |incrementPosition (fun k => X0 (k + 1))
        (rowIncrement N M (brownianRow (fun j => W j ω) t M)) n -
          rbmPosition (fun j => W j ω) X0 t.coe_nonneg ((n : ℕ) + 1)|} ≤ η := by
  have h1 := tendstoInMeasure_of_tendsto_ae (μ := μ)
    (fun M =>
      (aemeasurable_incrementPosition hW (fun k => X0 (k + 1)) t N M n).aestronglyMeasurable)
    (Eventually.of_forall fun ω =>
      tendsto_incrementPosition_brownian (fun j => W j ω) hX0 ht n.isLt)
  have h2 := (tendstoInMeasure_iff_norm.mp h1) δ hδ
  filter_upwards [h2.eventually_le_const (ENNReal.ofReal_pos.mpr hη)] with M hM
  exact ENNReal.toReal_le_of_le_ofReal hη.le hM

/-- **M2a** (NQR (1.2)): the gap probabilities of low-density TASEP converge to those of
reflected Brownian motions, at every threshold. -/
theorem tasepGapTendstoRbm : TasepGapTendstoRbm.{u} := by
  intro Ω _ μ _ W hW hind X0 hX0 t ht N m n _ a
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · have hm : IsEmpty (Fin m) := ⟨fun i => hN.false (n i)⟩
    have hp (κ : ℕ) := TASEP.law_isProbabilityMeasure (⟨(κ : ℝ) * t, by positivity⟩ : ℝ≥0)
      (tasepLowDensityConfig X0 hX0 N κ)
    simp only [IsEmpty.forall_iff, Set.ofPred_true, probReal_univ]
    exact tendsto_const_nhds
  lift t to ℝ≥0 using ht.le
  have ht0 : 0 < t := ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  let x : ℕ → ℝ := fun k => X0 (k + 1)
  let ξ : Fin m → Ω → ℝ := fun i ω => rbmPosition (fun j => W j ω) X0 ht.le ((n i : ℕ) + 1)
  set η : ℝ := ε / 4 with hηdef
  have hη : 0 < η := by positivity
  set η' : ℝ := η / (2 * (m + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  -- The scale at which the levels are separated from the positions.
  obtain ⟨k, hk⟩ := (eventually_all.mpr fun i : Fin m =>
    eventually_measureReal_abs_sub_le hW hind hX0 ht0 (n i) (a i) hη').exists
  set δ : ℝ := 1 / ((k : ℝ) + 1) / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ4 : 1 / ((k : ℝ) + 1) = 4 * δ := by rw [hδdef]; ring
  simp_rw [hδ4] at hk
  -- The coarse grid.
  obtain ⟨M, hMT, hMB⟩ := ((eventually_tasep_gap_squeeze X0 hX0 ht0 n a hδ hη).and
    (eventually_all.mpr fun i : Fin m =>
      eventually_measureReal_grid_error_le hW hX0 ht0 (n i) hδ hη')).exists
  let F : Fin m → (Fin N × Fin M → ℝ) → ℝ := fun i D => incrementPosition x D (n i)
  have hF (i : Fin m) : Continuous (F i) := continuous_incrementPosition x _
  have hclosed : IsClosed {D | ∀ i, a i - δ ≤ F i D} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hF i)
  have hopen : IsOpen {D | ∀ i, a i + δ < F i D} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hF i)
  have hconv := tendsto_pi_scaledPoissonLaw (Fin N × Fin M) (gridStep t M)
  -- The Brownian side.
  let D : Ω → Fin N × Fin M → ℝ := fun ω => rowIncrement N M (brownianRow (fun j => W j ω) t M)
  have hD : HasLaw D (Measure.pi fun _ => gaussianReal 0 (gridStep t M)) μ :=
    hasLaw_brownianIncrement hW hind t N M
  have hlawD (B : Set (Fin N × Fin M → ℝ)) (hB : MeasurableSet B) :
      (Measure.pi fun _ : Fin N × Fin M => gaussianReal 0 (gridStep t M)).real B =
        μ.real {ω | D ω ∈ B} := by
    rw [← hD.map_eq, map_measureReal_apply_of_aemeasurable hD.aemeasurable hB]
    rfl
  let bad : Set Ω := ⋃ i, ({ω | |ξ i ω - a i| ≤ 4 * δ} ∪ {ω | δ ≤ |F i (D ω) - ξ i ω|})
  have hbad : μ.real bad ≤ η := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (measureReal_union_le _ _).trans
      (add_le_add (hk i) (hMB i))).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hη'def]
    rw [show (m : ℝ) * (η / (2 * (m + 1)) + η / (2 * (m + 1))) = η * (m / (m + 1)) by
      field_simp; ring]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr (by linarith))
  have hgood {ω : Ω} (hω : ω ∉ bad) (i : Fin m) :
      4 * δ < |ξ i ω - a i| ∧ |F i (D ω) - ξ i ω| < δ := by
    simp only [bad, Set.mem_iUnion, not_exists, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_le] at hω
    exact hω i
  set p := μ.real {ω | ∀ i, a i < ξ i ω}
  have hupper : μ.real {ω | D ω ∈ {D | ∀ i, a i - δ ≤ F i D}} ≤ p + η := by
    refine (measureReal_mono (s₂ := {ω | ∀ i, a i < ξ i ω} ∪ bad) fun ω hω => ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl hbad))
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · refine Or.inl fun i => ?_
      obtain ⟨h1, h2⟩ := hgood hb i
      have h3 := hω i
      have h4 := (abs_lt.mp h2).2
      rcases lt_abs.mp h1 with h1 | h1 <;> linarith
  have hlower : p ≤ μ.real {ω | D ω ∈ {D | ∀ i, a i + δ < F i D}} + η := by
    refine (measureReal_mono (s₂ := {ω | D ω ∈ {D | ∀ i, a i + δ < F i D}} ∪ bad)
      fun ω hω => ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hbad))
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · refine Or.inl fun i => ?_
      obtain ⟨h1, h2⟩ := hgood hb i
      have h3 : a i < ξ i ω := hω i
      have h4 := (abs_lt.mp h2).1
      rcases lt_abs.mp h1 with h1 | h1 <;> linarith
  rw [← hlawD _ hclosed.measurableSet] at hupper
  rw [← hlawD _ hopen.measurableSet] at hlower
  filter_upwards [hMT, eventually_closed_le hconv hclosed hη, eventually_open_ge hconv hopen hη]
    with κ hκ hc ho
  simp only [ProbabilityMeasure.coe_mk] at hc ho
  have hlaw : (⟨(κ : ℝ) * t, by positivity⟩ : ℝ≥0) = ((κ : ℝ≥0) * t : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  rw [hlaw, Real.dist_eq, abs_lt]
  obtain ⟨h1, h2⟩ := hκ
  constructor <;> linarith

end KPZIdentification.RBM.TasepToRbm

end
