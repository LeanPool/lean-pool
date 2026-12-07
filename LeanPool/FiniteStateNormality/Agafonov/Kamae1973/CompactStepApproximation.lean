/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactNormalityDescends
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Uniform finite-step approximation of compact windows

A continuous observable on a finite power of a compact metric alphabet is
uniformly approximated by an observable of a sufficiently fine finite
continuity quantization. The corresponding finite-step integral is exactly
the finite Bernoulli average. This is the approximation step in Kamae's
compact-metric reduction, Section 2.3 (1973), pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Choose one point in each nonempty fiber of a finite quantization.
The surjectivity field makes this choice available even for zero-mass cells.
Kamae (1973), compact-metric reduction, Section 2.3. -/
private noncomputable def compactStepRepresentative
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) : X :=
  Classical.choose (q.onto a)

/-- The chosen representative has the requested quantization label.
Kamae (1973), compact-metric reduction, Section 2.3. -/
private theorem compactStepRepresentative_code
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) :
    q.code (compactStepRepresentative q a) = a := by
  exact Classical.choose_spec (q.onto a)

/-- The set of windows carrying one prescribed finite quantization word.
Kamae (1973), compact-metric reduction, Section 2.3. -/
private def compactStepCell
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) : Set (Fin r → X) :=
  {w | quantizeWindow q w = u}

/-- A quantization cylinder is a finite product of its one-coordinate cells.
Kamae (1973), compact-metric reduction, Section 2.3. -/
private theorem compactStepCell_eq_pi
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    compactStepCell q r u =
      Set.pi Set.univ (fun j => quantizationCell q (u j)) := by
  ext w
  simp only [Set.mem_pi, Set.mem_univ, forall_const]
  exact funext_iff

/-- Finite quantization cylinders are measurable.
Kamae (1973), compact-metric reduction, Section 2.3. -/
private theorem compactStepCell_measurable
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    MeasurableSet (compactStepCell q r u) := by
  rw [compactStepCell_eq_pi]
  refine MeasurableSet.pi Set.countable_univ ?_
  intro j hj
  change MeasurableSet (q.code ⁻¹' ({u j} : Set (Fin q.size)))
  exact q.measurable_code (MeasurableSet.singleton (u j))

/-- The product probability of a quantization cylinder is its finite
Bernoulli word mass. Kamae (1973), compact-metric reduction, Section 2.3. -/
private theorem compactStepCell_measure_real
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (u : Fin r → Fin q.size) :
    (Measure.pi (fun _ : Fin r => P)).real (compactStepCell q r u) =
      (quantizationLetterLaw P q).wordMass (List.ofFn u) := by
  simp [measureReal_def, compactStepCell_eq_pi, Measure.pi_pi,
    quantizationLetterLaw, quantizationMass,
    LetterDistribution.wordMass_ofFn, ENNReal.toReal_prod]

/-- Approximate a continuous window observable uniformly by a finite-step
function on a sufficiently fine member of the nested quantization family.
Kamae (1973), compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem compactWindow_approx_step
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X]
    (P : Measure X)
    (Q : CompactPartitionFamily X P)
    (r : ℕ) (F : (Fin r → X) → ℝ)
    (hF : Continuous F) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ)
      (G : (Fin r → Fin (Q.stage m).size) → ℝ),
      ∀ w : Fin r → X,
        |F w - G (quantizeWindow (Q.stage m) w)| < ε := by
  classical
  have hUniform : UniformContinuous F :=
    CompactSpace.uniformContinuous_of_continuous hF
  obtain ⟨δ, hδ, hclose⟩ :=
    (Metric.uniformContinuous_iff.mp hUniform) ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hden : δ⁻¹ < ((m + 1 : ℕ) : ℝ) := by
    exact lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
  have hmesh : 1 / ((m + 1 : ℕ) : ℝ) < δ := by
    calc
      1 / ((m + 1 : ℕ) : ℝ) < 1 / δ⁻¹ :=
        one_div_lt_one_div_of_lt (inv_pos.mpr hδ) hden
      _ = δ := by simp
  let G : (Fin r → Fin (Q.stage m).size) → ℝ :=
    fun u => F (fun j => compactStepRepresentative (Q.stage m) (u j))
  refine ⟨m, G, ?_⟩
  intro w
  have hdist :
      dist w (fun j =>
        compactStepRepresentative (Q.stage m)
          ((Q.stage m).code (w j))) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro j
    have hcode :
        (Q.stage m).code (w j) =
          (Q.stage m).code
            (compactStepRepresentative (Q.stage m)
              ((Q.stage m).code (w j))) := by
      simp [compactStepRepresentative_code]
    exact lt_trans
      (Q.fine m (w j)
        (compactStepRepresentative (Q.stage m)
          ((Q.stage m).code (w j))) hcode)
      hmesh
  have hvalue := hclose hdist
  simpa [G, quantizeWindow, Real.dist_eq] using hvalue

/-- Integrating a finite-step window observable against the product law is
the finite sum of its values weighted by the quantized Bernoulli word mass.
Kamae (1973), compact-metric reduction, Section 2.3, pp. 123–124. -/
theorem compactQuantizedStep_integral
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P)
    (r : ℕ) (G : (Fin r → Fin q.size) → ℝ) :
    (∫ w : Fin r → X,
      G (quantizeWindow q w) ∂(Measure.pi (fun _ : Fin r => P))) =
      ∑ u : Fin r → Fin q.size,
        (quantizationLetterLaw P q).wordMass (List.ofFn u) * G u := by
  classical
  let μ : Measure (Fin r → X) := Measure.pi (fun _ : Fin r => P)
  have hpoint (w : Fin r → X) :
      G (quantizeWindow q w) =
        ∑ u : Fin r → Fin q.size,
          (compactStepCell q r u).indicator (fun _ => G u) w := by
    symm
    calc
      _ = (compactStepCell q r (quantizeWindow q w)).indicator
          (fun _ => G (quantizeWindow q w)) w := by
        apply Finset.sum_eq_single (quantizeWindow q w)
        · intro u _ hne
          have hn : quantizeWindow q w ≠ u := Ne.symm hne
          simp [compactStepCell, Set.indicator, hn]
        · simp
      _ = _ := by simp [compactStepCell, Set.indicator]
  calc
    (∫ w : Fin r → X, G (quantizeWindow q w) ∂μ) =
        ∫ w : Fin r → X,
          ∑ u : Fin r → Fin q.size,
            (compactStepCell q r u).indicator (fun _ => G u) w ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∑ u : Fin r → Fin q.size,
          ∫ w : Fin r → X,
            (compactStepCell q r u).indicator (fun _ => G u) w ∂μ := by
      rw [integral_finsetSum]
      intro u hu
      exact Integrable.indicator (integrable_const (G u))
        (compactStepCell_measurable q r u)
    _ = ∑ u : Fin r → Fin q.size,
          μ.real (compactStepCell q r u) * G u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [integral_indicator_const (G u) (compactStepCell_measurable q r u)]
      simp [smul_eq_mul]
    _ = ∑ u : Fin r → Fin q.size,
          (quantizationLetterLaw P q).wordMass (List.ofFn u) * G u := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [compactStepCell_measure_real]


end

end Agafonov.Kamae1973
