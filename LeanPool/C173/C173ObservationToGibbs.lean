/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ObservedWords
public import LeanPool.C173.C173SharedCalibration
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Transport equality of the observed finite laws to Gibbs expectations of shared words. -/

@[expose] public section

open Function MeasureTheory MvPolynomial ProbabilityTheory Set
open C173CollectiveCommutator C173OperatorWords

namespace C173.ObservationToGibbs

noncomputable section

open ScalarExtractor (force)
open ObservedWords
open SharedCalibration

/-- Substitute the negative of the generator letter, keeping the readout letter fixed. -/
def flipGenerator : ObservablePolynomial →ₐ[ℝ] ObservablePolynomial :=
  MonoidAlgebra.lift ℝ ObservablePolynomial (FreeMonoid Bool)
    (FreeMonoid.lift fun b ↦ if b then readoutWord else -generatorWord)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem eval_flipGenerator_letter (H M : Module.End ℝ E) (b : Bool) :
    evalObservablePolynomial (-H) M
      (flipGenerator (MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of b))) =
    evalObservablePolynomial H M (MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of b)) := by
  rw [flipGenerator, MonoidAlgebra.lift_of, FreeMonoid.lift_eval_of,
    evalObservablePolynomial_letter]
  cases b
  · change evalObservablePolynomial (-H) M (-generatorWord) = H
    rw [map_neg, eval_generatorWord, neg_neg]
  · change evalObservablePolynomial (-H) M readoutWord = M
    exact eval_readoutWord (-H) M

/-- Evaluating the substituted word at `L = -H` recovers the desired `H,M` word. -/
theorem eval_flipGenerator (H M : Module.End ℝ E) (w : ObservablePolynomial) :
    evalObservablePolynomial (-H) M (flipGenerator w) = evalObservablePolynomial H M w := by
  refine MonoidAlgebra.induction_on (motive := fun q ↦
    evalObservablePolynomial (-H) M (flipGenerator q) = evalObservablePolynomial H M q) w
    ?_ ?_ ?_
  · intro q
    induction q using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of b => exact eval_flipGenerator_letter H M b
    | mul p q hp hq => simp only [map_mul, hp, hq]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro r p hp
    simp only [map_smul, hp]

variable {ι κ Ω Ω' : Type*} [Fintype ι] [Fintype κ]
  [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [Fintype ι] in
private theorem iterate_mulOp (f p : Poly ι) (r : ℕ) :
    ((mulOp f)^[r]) p = f ^ r * p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iterate_succ_apply', ih, pow_succ']
    change f * (f ^ r * p) = (f * f ^ r) * p
    rw [mul_assoc]

private theorem multiplyReadout_eq_iterate (powers : ℕ → ℕ) :
    (multiplyReadout powers : ℕ → Poly ι → Poly ι) =
      fun j ↦ (mulOp (readout : Poly ι))^[powers j] := by
  funext j p
  exact (iterate_mulOp readout p (powers j)).symm

private theorem weightedGenerator_shrink
    {μ : Measure Ω} {X : ℝ → Ω → ι → ℝ} {powers : ℕ → ℕ}
    {L : Poly ι → Poly ι} {δ d : ℝ}
    (h : HasWeightedGenerator μ X powers L d) (hδ : δ ≤ d) :
    HasWeightedGenerator μ X powers L δ := by
  intro ts hts u hu p
  exact h ts (fun t ht ↦ ⟨(hts t ht).1, (hts t ht).2.trans_le hδ⟩)
    u ⟨hu.1, hu.2.trans_le hδ⟩ p

/-- A process with the exact normalized initial Gibbs law has the checked Gibbs
expectation for any polynomial of its initial state. -/
theorem initial_gibbs_integral {μ : Measure Ω} {X : ℝ → Ω → ι → ℝ}
    (g h : ι → ℝ) (K : ι → ι → ℝ) (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T)
    (hX : HasLaw (X 0) (gibbsMeasure g h K T) μ) (p : Poly ι) :
    (∫ w, eval (X 0 w) p ∂μ) = gibbsExpectationLinear g h K hg hT p := by
  change (∫ w, eval (X 0 w) p ∂μ) = ∫ x, eval x p ∂gibbsMeasure g h K T
  exact hX.integral_comp (MvPolynomial.continuous_eval p).aestronglyMeasurable

private theorem common_budget_width (length : ℕ) {H d₁ d₂ : ℝ}
    (hH : 0 < H) (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    ∃ δ, 0 < δ ∧ δ ≤ d₁ ∧ δ ≤ d₂ ∧ (length : ℝ) * δ ≤ H := by
  have hden : 0 < (length : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  let δ := min (min d₁ d₂) (H / ((length : ℝ) + 1))
  have hδ : 0 < δ := lt_min (lt_min h₁ h₂) (div_pos hH hden)
  refine ⟨δ, hδ, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  calc
    (length : ℝ) * δ ≤ ((length : ℝ) + 1) * δ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = δ * ((length : ℝ) + 1) := mul_comm _ _
    _ ≤ H := (le_div_iff₀ hden).mp (min_le_right _ _)

/-- Equality of the observed finite-dimensional laws on a positive interval gives
equal exact Gibbs expectations for every shared original-generator/readout word.
Each model may supply its own positive local gap width for each power array. -/
theorem gibbsExpectation_eq_of_sameFiniteLaws
    {μ : Measure Ω} {ν : Measure Ω'} {X : ℝ → Ω → ι → ℝ} {X' : ℝ → Ω' → κ → ℝ}
    (g h : ι → ℝ) (K : ι → ι → ℝ) (g' h' : κ → ℝ) (K' : κ → κ → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    {T T' horizon : ℝ} (hT : 0 < T) (hT' : 0 < T') (horizon_pos : 0 < horizon)
    (hX : HasLaw (X 0) (gibbsMeasure g h K T) μ)
    (hX' : HasLaw (X' 0) (gibbsMeasure g' h' K' T') ν)
    (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (X t w))
      (fun t w ↦ scalarReadout (X' t w)) (Icc 0 horizon))
    (hstep : ∀ powers, ∃ δ > 0,
      HasWeightedGenerator μ X powers (-physicalOp T (force K g h) : Op ι) δ)
    (hstep' : ∀ powers, ∃ δ > 0,
      HasWeightedGenerator ν X' powers (-physicalOp T' (force K' g' h') : Op κ) δ)
    (w : ObservablePolynomial) :
    gibbsExpectationLinear g h K hg hT
      (evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) w 1) =
    gibbsExpectationLinear g' h' K' hg' hT'
      (evalObservablePolynomial (physicalOp T' (force K' g' h')) (mulOp readout) w 1) := by
  let H := physicalOp T (force K g h)
  let H' := physicalOp T' (force K' g' h')
  let M := mulOp (readout : Poly ι)
  let M' := mulOp (readout : Poly κ)
  let Φ := gibbsExpectationLinear g h K hg hT
  let Φ' := gibbsExpectationLinear g' h' K' hg' hT'
  have hcore : ∀ (powers : ℕ → ℕ) (rs : List ℕ), powers rs.length = 0 →
      Φ (coreWord (-H : Op ι) (fun j ↦ M^[powers j]) 0 rs 1) =
        Φ' (coreWord (-H' : Op κ) (fun j ↦ M'^[powers j]) 0 rs 1) := by
    intro powers rs hp
    obtain ⟨d₁, hd₁, h₁⟩ := hstep powers
    obtain ⟨d₂, hd₂, h₂⟩ := hstep' powers
    obtain ⟨δ, hδ, hδ₁, hδ₂, hbudget⟩ :=
      common_budget_width rs.length horizon_pos hd₁ hd₂
    have hw := physicalCoreWord_eq_of_sameFiniteLaws hLaw powers (-H : Op ι) (-H' : Op κ)
      rs hδ hbudget (weightedGenerator_shrink h₁ hδ₁) (weightedGenerator_shrink h₂ hδ₂)
    simp only [hp, pow_zero, multiplyReadout_eq_iterate,
      initial_gibbs_integral g h K hg hT hX,
      initial_gibbs_integral g' h' K' hg' hT' hX'] at hw
    exact hw
  have heq := expectation_evalObservablePolynomial_eq_of_coreWords (-H) M (-H') M'
    Φ Φ' (1 : Poly ι) (1 : Poly κ) hcore (flipGenerator w)
  rw [eval_flipGenerator, eval_flipGenerator] at heq
  exact heq

/-- Finite-coordinate form of the expectation equality required by shared calibration. -/
theorem gibbsWordExpectation_eq_of_sameFiniteLaws {n m : ℕ}
    {μ : Measure Ω} {ν : Measure Ω'} {X : ℝ → Ω → Fin n → ℝ} {X' : ℝ → Ω' → Fin m → ℝ}
    (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (g' h' : Fin m → ℝ) (K' : Fin m → Fin m → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    {T T' horizon : ℝ} (hT : 0 < T) (hT' : 0 < T') (horizon_pos : 0 < horizon)
    (hX : HasLaw (X 0) (gibbsMeasure g h K T) μ)
    (hX' : HasLaw (X' 0) (gibbsMeasure g' h' K' T') ν)
    (hLaw : SameFiniteLawsOn μ ν (fun t w ↦ scalarReadout (X t w))
      (fun t w ↦ scalarReadout (X' t w)) (Icc 0 horizon))
    (hstep : ∀ powers, ∃ δ > 0,
      HasWeightedGenerator μ X powers (-physicalOp T (force K g h) : Op (Fin n)) δ)
    (hstep' : ∀ powers, ∃ δ > 0,
      HasWeightedGenerator ν X' powers (-physicalOp T' (force K' g' h') : Op (Fin m)) δ) :
    ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g' h' K' T' w := by
  intro w
  rw [gibbsWordExpectation_eq_linear g h K hg hT, gibbsWordExpectation_eq_linear g' h' K' hg' hT']
  exact gibbsExpectation_eq_of_sameFiniteLaws g h K g' h' K' hg hg' hT hT'
    horizon_pos hX hX' hLaw hstep hstep' w

end

end C173.ObservationToGibbs
