/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel

public import LeanPool.TwoHarmonicPrice.MidpointLaws
public import LeanPool.TwoHarmonicPrice.NativeFrontierEpigraph

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite-time weighted generator probabilities for C201 Appendix B

The probability law retains the physical observation. Its weighted part is the
original law with the excursion density, and the remaining mass is a null atom.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C201.AppendixB

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mass assigned to a physical observation. At zero length it is zero. -/
def physicalFrontierDensity (m l u : ℝ) : ℝ :=
  l ^ 2 * midpointWeight u / (2 * m)

/-- The weighted excursion law on the original observation space. -/
def physicalFrontierExcursionMeasure (S : Measure Ω) (m : ℝ) (l u : Ω → ℝ) : Measure Ω :=
  S.withDensity fun ω => ENNReal.ofReal (physicalFrontierDensity m (l ω) (u ω))

/-- Adjoin one null atom carrying the deficit of the weighted excursion law. -/
def physicalFrontierProbability (S : Measure Ω) (m : ℝ) (l u : Ω → ℝ) : Measure (Ω ⊕ Unit) :=
  let ν := physicalFrontierExcursionMeasure S m l u
  ν.map Sum.inl + (1 - ν univ) • Measure.dirac (Sum.inr ())

/-- The literal excursion moment on the weighted law and zero at the null atom. -/
def physicalFrontierHarmonic (n : ℕ) (l u : Ω → ℝ) : Ω ⊕ Unit → ℝ :=
  Sum.elim (fun ω => frontierMoment n (l ω) (u ω)) (fun _ => 0)

/-- The literal excursion energy on the weighted law and zero at the null atom. -/
def physicalFrontierCost (l u : Ω → ℝ) : Ω ⊕ Unit → ℝ :=
  Sum.elim (fun ω => frontierEnergy (l ω) (u ω)) (fun _ => 0)

private theorem measurable_tanh_frontier : Measurable Real.tanh := by
  rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from
      funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable

private theorem measurable_frontierTilt : Measurable frontierTilt := by
  exact
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.div measurable_tanh_frontier)

private theorem midpointWeight_mul_frontierTilt (u : ℝ) :
    midpointWeight u * frontierTilt u = 1 := by
  by_cases hu : u = 0
  · simp [midpointWeight_eq, frontierTilt, hu]
  have ht : Real.tanh u ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hu) (Real.cosh_pos u).ne'
  rw [midpointWeight_eq, frontierTilt, ite_eq_right hu, ite_eq_right hu]
  field_simp

private theorem sq_mul_midpointWeight (u : ℝ) : u ^ 2 * midpointWeight u = u * Real.tanh u := by
  by_cases hu : u = 0
  · simp [hu]
  rw [midpointWeight_eq, ite_eq_right hu]
  field_simp [hu]

private theorem physicalFrontierDensity_nonneg {m : ℝ} (hm : 0 < m) (l u : ℝ) :
    0 ≤ physicalFrontierDensity m l u :=
  div_nonneg (mul_nonneg (sq_nonneg _) (midpointWeight_nonneg _)) (by positivity)

private theorem density_mul_moment {m : ℝ} (hm : 0 < m) (n : ℕ) (l u : ℝ) :
    physicalFrontierDensity m l u * frontierMoment n l u = (1 - Real.cos ((n : ℝ) * l)) / m := by
  by_cases hl : l = 0
  · simp [physicalFrontierDensity, frontierMoment, hl]
  calc
    _ = (midpointWeight u * frontierTilt u) * ((1 - Real.cos ((n : ℝ) * l)) / m) := by
      unfold physicalFrontierDensity frontierMoment
      field_simp [hm.ne', hl]
    _ = _ := by rw [midpointWeight_mul_frontierTilt, one_mul]

private theorem density_mul_energy {m : ℝ} (hm : 0 < m) (l u : ℝ) :
    physicalFrontierDensity m l u * frontierEnergy l u =
      if l = 0 then 0 else (2 * (u * Real.tanh u)) / m := by
  by_cases hl : l = 0
  · simp [physicalFrontierDensity, frontierEnergy, hl]
  rw [ite_eq_right hl, ← sq_mul_midpointWeight]
  unfold physicalFrontierDensity frontierEnergy
  field_simp [hm.ne', hl]
  ring

private theorem measurable_density {m : ℝ} {l u : Ω → ℝ} (hl : Measurable l)
    (hu : Measurable u) : Measurable (fun ω => physicalFrontierDensity m (l ω) (u ω)) :=
  ((hl.pow_const 2).mul (continuous_midpointWeight.measurable.comp hu)).div_const _

/-- The actual weighted law is a subprobability from the clock-averaged
weighted lifted-displacement estimate and the shorter-angle inequality. -/
theorem physicalFrontierExcursionMeasure_mass_le {S : Measure Ω} {m : ℝ} {l u Z : Ω → ℝ}
    (hm : 0 < m) (hl : Measurable l) (hu : Measurable u) (hl₀ : ∀ ω, 0 ≤ l ω)
    (hlZ : ∀ ω, l ω ≤ |Z ω|) (hZ : Integrable (fun ω => (Z ω) ^ 2 * midpointWeight (u ω)) S)
    (hweighted : (∫ ω, (Z ω) ^ 2 * midpointWeight (u ω) ∂S) ≤ 2 * m) :
    physicalFrontierExcursionMeasure S m l u univ ≤ 1 := by
  let f : Ω → ℝ := fun ω => (l ω) ^ 2 * midpointWeight (u ω)
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω => mul_nonneg (sq_nonneg _) (midpointWeight_nonneg _)
  have hf_le : ∀ ω, f ω ≤ (Z ω) ^ 2 * midpointWeight (u ω) := by
    intro ω
    have hsq : (l ω) ^ 2 ≤ |Z ω| ^ 2 := pow_le_pow_left₀ (hl₀ ω) (hlZ ω) 2
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (midpointWeight_nonneg _)
  have hfm : Measurable f :=
    (hl.pow_const 2).mul (continuous_midpointWeight.measurable.comp hu)
  have hf : Integrable f S :=
    hZ.mono' hfm.aestronglyMeasurable <|
      ae_of_all S fun ω => by
        rw [Real.norm_of_nonneg (hf_nonneg ω)]
        exact hf_le ω
  have hmass : (∫ ω, physicalFrontierDensity m (l ω) (u ω) ∂S) ≤ 1 := by
    change (∫ ω, f ω / (2 * m) ∂S) ≤ 1
    rw [integral_div, div_le_iff₀ (by positivity : 0 < 2 * m), one_mul]
    exact (integral_mono hf hZ hf_le).trans hweighted
  unfold physicalFrontierExcursionMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdi : Integrable (fun ω => physicalFrontierDensity m (l ω) (u ω)) S :=
    hf.div_const (2 * m)
  rw [←
    ofReal_integral_eq_lintegral_ofReal hdi
      (ae_of_all S fun ω => physicalFrontierDensity_nonneg hm (l ω) (u ω))]
  simpa using ENNReal.ofReal_le_ofReal hmass

/-- The weighted paths and the single null atom together have total mass one. -/
theorem physicalFrontierProbability_isProbability {S : Measure Ω} {m : ℝ} {l u : Ω → ℝ}
    (hν : physicalFrontierExcursionMeasure S m l u univ ≤ 1) :
    IsProbabilityMeasure (physicalFrontierProbability S m l u) := by
  constructor
  unfold physicalFrontierProbability
  rw [add_apply, Measure.map_apply measurable_inl MeasurableSet.univ, preimage_univ,
    smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    add_tsub_cancel_of_le hν]

private theorem integral_physicalFrontierProbability {S : Measure Ω} {m : ℝ} {l u : Ω → ℝ}
    {g : Ω → ℝ} (hg : Measurable g)
    (hνg : Integrable g (physicalFrontierExcursionMeasure S m l u)) :
    Integrable (Sum.elim g (fun _ : Unit => 0)) (physicalFrontierProbability S m l u) ∧
      (∫ x, Sum.elim g (fun _ : Unit => 0) x ∂physicalFrontierProbability S m l u) =
        ∫ ω, g ω ∂physicalFrontierExcursionMeasure S m l u := by
  let ν := physicalFrontierExcursionMeasure S m l u
  let c := 1 - ν univ
  let G : Ω ⊕ Unit → ℝ := Sum.elim g (fun _ => 0)
  have hG : Measurable G := hg.sumElim measurable_const
  have hνG : Integrable G (ν.map Sum.inl) :=
    (integrable_map_measure hG.aestronglyMeasurable measurable_inl.aemeasurable).2 hνg
  have hc : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hdirac : Integrable G (Measure.dirac (Sum.inr ())) :=
    integrable_dirac' hG.stronglyMeasurable (by simp [G])
  have hcG := hdirac.smul_measure hc
  change
    Integrable G (ν.map Sum.inl + c • Measure.dirac (Sum.inr ())) ∧
      (∫ x, G x ∂(ν.map Sum.inl + c • Measure.dirac (Sum.inr ()))) = _
  refine ⟨hνG.add_measure hcG, ?_⟩
  rw [integral_add_measure hνG hcG,
    integral_map measurable_inl.aemeasurable hG.aestronglyMeasurable, integral_smul_measure,
    integral_dirac' _ _ hG.stronglyMeasurable]
  simp [G, ν]

private theorem withDensity_physicalFrontier_readback {S : Measure Ω} {m : ℝ} {l u : Ω → ℝ}
    {g : Ω → ℝ} (hm : 0 < m) (hl : Measurable l) (hu : Measurable u) :
    (Integrable g (physicalFrontierExcursionMeasure S m l u) ↔
        Integrable (fun ω => physicalFrontierDensity m (l ω) (u ω) * g ω) S) ∧
      (∫ ω, g ω ∂physicalFrontierExcursionMeasure S m l u) =
        ∫ ω, physicalFrontierDensity m (l ω) (u ω) * g ω ∂S := by
  have hdm := (measurable_density (m := m) hl hu).ennreal_ofReal
  have hdtop : ∀ᵐ ω ∂S, ENNReal.ofReal (physicalFrontierDensity m (l ω) (u ω)) < ∞ :=
    ae_of_all S fun _ => ENNReal.ofReal_lt_top
  have hd :
    ∀ ω,
      (ENNReal.ofReal (physicalFrontierDensity m (l ω) (u ω))).toReal =
        physicalFrontierDensity m (l ω) (u ω) :=
    fun ω => ENNReal.toReal_ofReal (physicalFrontierDensity_nonneg hm (l ω) (u ω))
  unfold physicalFrontierExcursionMeasure
  exact
    ⟨by
      simpa only [hd, smul_eq_mul] using
        (integrable_withDensity_iff_integrable_smul' hdm hdtop (g := g)),
      by
      simpa only [hd, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul hdm hdtop g)⟩

/-- Every harmonic expectation of the one augmented probability reads back
to the stated physical correlation, including the zero-length branch. -/
theorem physicalFrontierHarmonic_readback {S : Measure Ω} [IsProbabilityMeasure S] {m : ℝ}
    {l u : Ω → ℝ} (hm : 0 < m) (hl : Measurable l) (hu : Measurable u) (n : ℕ) :
    Integrable (physicalFrontierHarmonic n l u) (physicalFrontierProbability S m l u) ∧
      (∫ x, physicalFrontierHarmonic n l u x ∂physicalFrontierProbability S m l u) =
        (1 - physicalFrontierCorrelation S n l) / m := by
  let f : Ω → ℝ := fun ω => Real.cos ((n : ℝ) * l ω)
  have hfm : Measurable f := Real.continuous_cos.measurable.comp (measurable_const.mul hl)
  have hf : Integrable f S :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 <|
      ae_of_all S fun ω => by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one ((n : ℝ) * l ω)
  let g : Ω → ℝ := fun ω => frontierMoment n (l ω) (u ω)
  have hg : Measurable g :=
    (measurable_frontierTilt.comp hu).mul
      ((measurable_const.mul (measurable_const.sub hfm)).div (hl.pow_const 2))
  obtain ⟨hgd, hind⟩ := withDensity_physicalFrontier_readback (g := g) (S := S) hm hl hu
  have hcancel : ∀ ω, physicalFrontierDensity m (l ω) (u ω) * g ω = (1 - f ω) / m := fun ω =>
    density_mul_moment hm n (l ω) (u ω)
  have hνg : Integrable g (physicalFrontierExcursionMeasure S m l u) := by
    apply hgd.mpr
    simpa only [hcancel, Pi.sub_apply] using ((integrable_const (1 : ℝ)).sub hf).div_const m
  obtain ⟨hi, he⟩ := integral_physicalFrontierProbability hg hνg
  refine ⟨hi, ?_⟩
  change (∫ x, Sum.elim g (fun _ : Unit => 0) x ∂physicalFrontierProbability S m l u) = _
  rw [he, hind]
  simp only [hcancel, integral_div]
  rw [integral_sub (integrable_const (1 : ℝ)) hf]
  simp [physicalFrontierCorrelation, f]

/-- The cost is integrable and uses precisely the entropy on positive lengths.
The entropy from zero-length observations can only enlarge the budget. -/
theorem physicalFrontierCost_readback {S : Measure Ω} {m : ℝ} {l u : Ω → ℝ} {σ : ℝ}
    (hm : 0 < m) (hl : Measurable l) (hu : Measurable u) (hu₀ : ∀ ω, 0 ≤ u ω)
    (hentropy : Integrable (fun ω => 2 * (u ω * Real.tanh (u ω))) S)
    (hbudget : (∫ ω, 2 * (u ω * Real.tanh (u ω)) ∂S) ≤ σ) :
    Integrable (physicalFrontierCost l u) (physicalFrontierProbability S m l u) ∧
      (∫ x, physicalFrontierCost l u x ∂physicalFrontierProbability S m l u) =
          ∫ ω in {ω | l ω ≠ 0}, (2 * (u ω * Real.tanh (u ω))) / m ∂S ∧
        (∫ x, physicalFrontierCost l u x ∂physicalFrontierProbability S m l u) ≤ σ / m := by
  let g : Ω → ℝ := fun ω => frontierEnergy (l ω) (u ω)
  let ent : Ω → ℝ := fun ω => 2 * (u ω * Real.tanh (u ω)) / m
  let posLength : Set Ω := {ω | l ω ≠ 0}
  have hp : MeasurableSet posLength := (hl (measurableSet_singleton 0)).compl
  have he₀ : ∀ ω, 0 ≤ ent ω := by
    intro ω
    have htu : 0 ≤ Real.tanh (u ω) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (hu₀ ω)) (Real.cosh_pos _).le
    exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hu₀ ω) htu)) hm.le
  have hg : Measurable g := (measurable_const.mul (hu.pow_const 2)).div (hl.pow_const 2)
  obtain ⟨hgd, hind⟩ := withDensity_physicalFrontier_readback (g := g) (S := S) hm hl hu
  have hcancel :
    ∀ ω, physicalFrontierDensity m (l ω) (u ω) * g ω = posLength.indicator ent ω := by
    intro ω
    rw [density_mul_energy hm]
    by_cases h : l ω = 0 <;> simp [posLength, ent, h]
  have hei : Integrable ent S := hentropy.div_const m
  have hi : Integrable (posLength.indicator ent) S := hei.indicator hp
  have hνg : Integrable g (physicalFrontierExcursionMeasure S m l u) := by
    apply hgd.mpr
    simpa only [hcancel] using hi
  obtain ⟨hint, hval⟩ := integral_physicalFrontierProbability hg hνg
  refine ⟨hint, ?_, ?_⟩
  · change (∫ x, Sum.elim g (fun _ : Unit => 0) x ∂physicalFrontierProbability S m l u) = _
    rw [hval, hind]
    simp only [hcancel, integral_indicator hp, posLength, ent]
  · change (∫ x, Sum.elim g (fun _ : Unit => 0) x ∂physicalFrontierProbability S m l u) ≤ _
    rw [hval, hind]
    simp only [hcancel]
    calc
      _ ≤ ∫ ω, ent ω ∂S :=
        integral_mono hi hei fun ω => by by_cases hω : ω ∈ posLength <;> simp [hω, he₀ ω]
      _ ≤ σ / m := by
        change (∫ ω, (2 * (u ω * Real.tanh (u ω))) / m ∂S) ≤ _
        rw [integral_div]
        exact div_le_div_of_nonneg_right hbudget hm.le

omit [MeasurableSpace Ω] in
/-- The probability's three coordinates are literal generator vectors. -/
theorem physicalFrontier_vector_mem_range {l u : Ω → ℝ} (hl₀ : ∀ ω, 0 ≤ l ω)
    (hlπ : ∀ ω, l ω ≤ Real.pi) (hu₀ : ∀ ω, 0 ≤ u ω) (x : Ω ⊕ Unit) :
    (physicalFrontierHarmonic 1 l u x, physicalFrontierHarmonic 2 l u x,
        physicalFrontierCost l u x) ∈
      range frontierVector := by
  cases x with
  | inr _ => exact ⟨.null, rfl⟩
  | inl ω =>
    by_cases h : l ω = 0
    · refine ⟨.null, ?_⟩
      simp [physicalFrontierHarmonic, physicalFrontierCost, frontierMoment, frontierEnergy,
        frontierVector, h]
    · exact
        ⟨.excursion (l ω) (u ω) (lt_of_le_of_ne (hl₀ ω) (fun he => h he.symm)) (hlπ ω)
            (hu₀ ω),
          rfl⟩

/-- The finite-time, physical weighted barycenter belongs to the original
closed upper epigraph once the clock-averaged displacement and entropy
bounds are available on the retained observation law. -/
theorem physicalFrontierEpigraph_mem {S : Measure Ω} [IsProbabilityMeasure S] {m σ : ℝ}
    {l u Z : Ω → ℝ} (hm : 0 < m) (hl : Measurable l) (hu : Measurable u) (hl₀ : ∀ ω, 0 ≤ l ω)
    (hlπ : ∀ ω, l ω ≤ Real.pi) (hu₀ : ∀ ω, 0 ≤ u ω) (hlZ : ∀ ω, l ω ≤ |Z ω|)
    (hZ : Integrable (fun ω => (Z ω) ^ 2 * midpointWeight (u ω)) S)
    (hweighted : (∫ ω, (Z ω) ^ 2 * midpointWeight (u ω) ∂S) ≤ 2 * m)
    (hentropy : Integrable (fun ω => 2 * (u ω * Real.tanh (u ω))) S)
    (hbudget : (∫ ω, 2 * (u ω * Real.tanh (u ω)) ∂S) ≤ σ) :
    ((1 - physicalFrontierCorrelation S 1 l) / m, (1 - physicalFrontierCorrelation S 2 l) / m,
        σ / m) ∈
      frontierEpigraph := by
  let _ :=
    physicalFrontierProbability_isProbability
      (physicalFrontierExcursionMeasure_mass_le hm hl hu hl₀ hlZ hZ hweighted)
  obtain ⟨h₁i, h₁⟩ := physicalFrontierHarmonic_readback (S := S) hm hl hu 1
  obtain ⟨h₂i, h₂⟩ := physicalFrontierHarmonic_readback (S := S) hm hl hu 2
  obtain ⟨hei, _, he⟩ := physicalFrontierCost_readback hm hl hu hu₀ hentropy hbudget
  have hmem :=
    frontierEpigraph_mem_of_generator_integrals h₁i h₂i hei
      (ae_of_all _ (physicalFrontier_vector_mem_range hl₀ hlπ hu₀)) he
  rwa [h₁, h₂] at hmem

end C201.AppendixB
