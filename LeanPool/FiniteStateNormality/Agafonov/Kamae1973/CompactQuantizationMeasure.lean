/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactRandomFillDefs
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.RandomFill
public import LeanPool.FiniteStateNormality.Agafonov.StreamBlockCounts
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Data.List.OfFn

/-!
# Measure bridge for compact-alphabet random filling

The quantization map pushes the compact-alphabet law to its finite letter
law, and its coordinatewise extension pushes the product law to the
corresponding Bernoulli product. The finite normality event is measurable
because each word frequency is a measurable function of finitely many
coordinates and convergence is a Borel condition. These are the measure
identities used in Kamae (1973), statement (4.9), pp. 142–147.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

/-- The finite letter law is the pushforward of the compact-alphabet law
under its quantization map. Kamae (1973), statement (4.9), pp. 142–147. -/
theorem quantizationLetterMeasure_eq_map
    {X : Type*} [MetricSpace X]
    [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) :
    letterMeasure (quantizationLetterLaw P q) =
      Measure.map q.code P := by
  classical
  ext s hs
  let t : Finset (Fin q.size) :=
    Finset.univ.filter (fun a => a ∈ s)
  have hpre :
      q.code ⁻¹' s = ⋃ a ∈ t, quantizationCell q a := by
    ext x
    simp [t, quantizationCell]
  have hdisj :
      Set.PairwiseDisjoint (↑t : Set (Fin q.size))
        (fun a : Fin q.size => quantizationCell q a) := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    apply hab
    change q.code x = a at hxa
    change q.code x = b at hxb
    exact hxa.symm.trans hxb
  have hmeas :
      ∀ a ∈ t, MeasurableSet (quantizationCell q a) := by
    intro a ha
    exact q.measurable_code (measurableSet_singleton a)
  have hcellUnion :
      P (q.code ⁻¹' s) =
        ∑ a ∈ t, P (quantizationCell q a) := by
    rw [hpre]
    exact measure_biUnion_finset hdisj hmeas
  have hfinite (a : Fin q.size) :
      P (quantizationCell q a) ≠ ∞ :=
    measure_ne_top P _
  have hcoeff (a : Fin q.size) :
      ENNReal.ofReal ((quantizationLetterLaw P q).prob a) =
        P (quantizationCell q a) := by
    simp [quantizationLetterLaw, quantizationMass,
      ENNReal.ofReal_toReal, hfinite a]
  have hletter :
      letterMeasure (quantizationLetterLaw P q) s =
        ∑ a ∈ t, P (quantizationCell q a) := by
    calc
      letterMeasure (quantizationLetterLaw P q) s =
          ∑ a : Fin q.size,
            if a ∈ s then
              ENNReal.ofReal ((quantizationLetterLaw P q).prob a)
            else 0 := by
          simp only [letterMeasure, sum_apply,
            smul_apply, smul_eq_mul, Measure.dirac_apply,
            Set.indicator_apply, mul_ite, Pi.one_apply, mul_one, mul_zero]
      _ = ∑ a ∈ t, P (quantizationCell q a) := by
          rw [← Finset.sum_filter]
          simp [t, hcoeff]
  calc
    letterMeasure (quantizationLetterLaw P q) s =
        ∑ a ∈ t, P (quantizationCell q a) := hletter
    _ = P (q.code ⁻¹' s) := hcellUnion.symm
    _ = Measure.map q.code P s :=
      (Measure.map_apply q.measurable_code hs).symm

private theorem measurableSet_prefixMatch
    {b : ℕ} (w : List (Fin b)) :
    MeasurableSet
      {z : ℕ → Fin b | prefixList z w.length == w} := by
  classical
  have hset :
      {z : ℕ → Fin b | prefixList z w.length == w} =
        ⋂ j : Fin w.length,
          {z : ℕ → Fin b | z j.val = w.get j} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, beq_iff_eq]
    constructor
    · intro hz
      have hlist :
          List.ofFn (fun j : Fin w.length => z j.val) =
            List.ofFn w.get := by
        calc
          List.ofFn (fun j : Fin w.length => z j.val) =
              prefixList z w.length := rfl
          _ = w := hz
          _ = List.ofFn w.get := (List.ofFn_get w).symm
      exact fun j => congrFun (List.ofFn_inj.mp hlist) j
    · intro hz
      have hfun :
          (fun j : Fin w.length => z j.val) = w.get :=
        funext hz
      change List.ofFn (fun j : Fin w.length => z j.val) = w
      rw [hfun, List.ofFn_get]
  rw [hset]
  refine MeasurableSet.iInter fun j => ?_
  have h : MeasurableSet
      ((fun f : ℕ → Fin b => f j.val) ⁻¹' ({w.get j} : Set (Fin b))) :=
    measurable_pi_apply j.val (measurableSet_singleton (w.get j))
  exact h

private theorem measurable_shiftSequence
    {b : ℕ} :
    Measurable
      (fun z : ℕ → Fin b => fun i : ℕ => z (i + 1)) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (i + 1)

private theorem measurable_blockCount
    {b : ℕ} (w : List (Fin b)) :
    ∀ n : ℕ,
      Measurable (fun z : ℕ → Fin b => blockCount z w n) := by
  intro n
  induction n with
  | zero =>
      simp [blockCount]
  | succ n ih =>
      have hhead :
          Measurable (fun z : ℕ → Fin b =>
            if prefixList z w.length == w then 1 else 0) :=
        Measurable.ite (measurableSet_prefixMatch w)
          measurable_const measurable_const
      have htail :
          Measurable (fun z : ℕ → Fin b =>
            blockCount (fun i => z (i + 1)) w n) :=
        ih.comp measurable_shiftSequence
      have hEq :
          (fun z : ℕ → Fin b => blockCount z w (n + 1)) =
            fun z =>
              (if prefixList z w.length == w then 1 else 0) +
                blockCount (fun i => z (i + 1)) w n := by
        funext z
        exact blockCount_succ_head z w n
      rw [hEq]
      exact hhead.add htail

private theorem measurable_wordFrequency
    {b : ℕ} (w : List (Fin b)) (n : ℕ) :
    Measurable
      (fun z : ℕ → Fin b =>
        (blockCount z w n : ℝ) / (n : ℝ)) := by
  have hcast : Measurable (fun k : ℕ => (k : ℝ)) :=
    measurable_of_countable (fun k : ℕ => (k : ℝ))
  exact (hcast.comp (measurable_blockCount w n)).div_const (n : ℝ)

/-- The set of weighted-normal finite-alphabet sequences is measurable.
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem weightedNormal_event_measurable
    {b : ℕ} (p : LetterDistribution b) :
    MeasurableSet {z : ℕ → Fin b | IsWeightedNormal p z} := by
  classical
  have hset :
      {z : ℕ → Fin b | IsWeightedNormal p z} =
        ⋂ k : ℕ, ⋂ w : Fin k → Fin b,
          {z : ℕ → Fin b |
            Tendsto
              (fun n : ℕ =>
                (blockCount z (List.ofFn w) n : ℝ) / (n : ℝ))
              atTop (𝓝 (p.wordMass (List.ofFn w)))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsWeightedNormal]
    constructor
    · intro hz k w
      exact hz (List.ofFn w)
    · intro hz w
      simpa [List.ofFn_get] using hz w.length w.get
  rw [hset]
  exact MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun w =>
      measurableSet_tendsto
        (𝓝 (p.wordMass (List.ofFn w)))
        (fun n => measurable_wordFrequency (List.ofFn w) n)

/-- The coordinatewise quantization of an independent compact-alphabet
sequence has the Bernoulli product law of the quantized letter distribution.
Kamae (1973), statement (4.9), pp. 142–147. -/
theorem quantizedNoiseMeasure_eq_map
    {X : Type*} [MetricSpace X]
    [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (q : CompactQuantization X P) :
    Measure.map (quantizeSequence q)
      (Measure.infinitePi (fun _ : ℕ => P)) =
        randomFillMeasure (quantizationLetterLaw P q) := by
  change
    Measure.map
      (fun ω : ℕ → X => fun i : ℕ => q.code (ω i))
      (Measure.infinitePi (fun _ : ℕ => P)) = _
  rw [Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => P)
    (f := fun _ : ℕ => q.code)
    (fun _ => q.measurable_code)]
  rw [← quantizationLetterMeasure_eq_map P q]

end Agafonov.Kamae1973
