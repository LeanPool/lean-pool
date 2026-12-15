/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.FiniteSampleCH
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic

/-! Physical Endpoint Law for the selected C153 scope. -/

@[expose] public section

noncomputable section

open Matrix Finset
open C153.FiniteSampleCH

namespace C153.PhysicalEndpointLaw


/-- The finite marked-event/virtual-hold mass for one uniformized step. -/
def stepMass {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (b a : Fin q) (r : ℤ) : ℝ :=
  m.rates a b r / Ω +
    if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0

theorem stepMass_nonneg {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b a : Fin q) (r : ℤ) : 0 ≤ stepMass m Ω b a r := by
  unfold stepMass
  have hrate : 0 ≤ m.rates a b r / Ω :=
    div_nonneg (m.rates_nonneg a b r) hΩ.le
  split_ifs with h
  · have hhold : 0 ≤ 1 - m.exitRate b / Ω := by
      have hdiv : m.exitRate b / Ω ≤ 1 := (div_le_one hΩ).mpr (hΩb b)
      linarith
    linarith
  · simpa using hrate

theorem stepMass_total {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (_hΩ : 0 < Ω) (b : Fin q) :
    ∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      stepMass m Ω b a r = 1 := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by simp
  have hbase :
      (∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        m.rates a b r / Ω) = m.exitRate b / Ω := by
    simp [Model.exitRate, Finset.sum_div]
  have hhold :
      (∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0) =
      1 - m.exitRate b / Ω := by
    have hnested (a : Fin q) (r : ℤ) :
        (if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0) =
        if a = b then (if r = 0 then 1 - m.exitRate b / Ω else 0) else 0 := by
      by_cases hab : a = b <;> by_cases hr : r = 0 <;> simp [hab, hr]
    simp_rw [hnested]
    simp [hzero]
  calc
    ∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), stepMass m Ω b a r =
        m.exitRate b / Ω + (1 - m.exitRate b / Ω) := by
      simp only [stepMass, Finset.sum_add_distrib]
      rw [hbase, hhold]
    _ = 1 := by ring

theorem stepMass_fourier {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (_hΩ : 0 < Ω) (b a : Fin q) (z : ℂ) :
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (stepMass m Ω b a r : ℂ) * z ^ r =
      ((1 : Matrix (Fin q) (Fin q) ℂ) +
        (Ω⁻¹ : ℂ) • m.tilted z) a b := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by simp
  have hbase (a : Fin q) :
      (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        ((m.rates a b r / Ω : ℝ) : ℂ) * z ^ r) =
      (Ω⁻¹ : ℂ) * (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (m.rates a b r : ℂ) * z ^ r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    push_cast
    ring
  by_cases hab : a = b
  · subst a
    have hholdsum :
        (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (((if r = 0 then 1 - m.exitRate b / Ω else 0 : ℝ) : ℂ) * z ^ r)) =
        (1 - m.exitRate b / Ω : ℝ) := by
      have hterm (r : ℤ) :
          (((if r = 0 then 1 - m.exitRate b / Ω else 0 : ℝ) : ℂ) * z ^ r) =
          if r = 0 then ((1 - m.exitRate b / Ω : ℝ) : ℂ) * z ^ r else 0 := by
        split_ifs <;> simp_all
      simp_rw [hterm]
      simp [hzero]
    have hterms :
        (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((stepMass m Ω b b r : ℂ) * z ^ r)) =
        (Ω⁻¹ : ℂ) * (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (m.rates b b r : ℂ) * z ^ r) +
          (1 - (m.exitRate b : ℂ) / (Ω : ℂ)) := by
      simp only [stepMass, Complex.ofReal_add, add_mul,
        Finset.sum_add_distrib]
      simp only [true_and]
      rw [hbase, hholdsum]
      push_cast
      ring
    rw [hterms]
    simp [Model.tilted, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  · have hterms :
        (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          ((stepMass m Ω b a r : ℂ) * z ^ r)) =
        (Ω⁻¹ : ℂ) * (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
          (m.rates a b r : ℂ) * z ^ r) := by
      simp only [stepMass, hab, false_and, ite_false, add_zero]
      exact hbase a
    rw [hterms]
    simp [Model.tilted, Matrix.add_apply, Matrix.smul_apply,
      hab, smul_eq_mul]

/-- An actual normalized finite-support law for one uniformization tick,
including counted self events and the virtual no-event hold. -/
def stepPMF {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b : Fin q) : PMF (Fin q × ℤ) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let f : Fin q × ℤ → ENNReal := fun p =>
    if p.2 ∈ I then ENNReal.ofReal (stepMass m Ω b p.1 p.2) else 0
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin q)).product I, f p = 1 := by
    calc
      (∑ p ∈ (Finset.univ : Finset (Fin q)).product I, f p) =
          ∑ a : Fin q, ∑ r ∈ I, f (a, r) := Finset.sum_product _ _ _
      _ = ∑ a : Fin q, ∑ r ∈ I, ENNReal.ofReal (stepMass m Ω b a r) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro r hr
        simp [f, hr]
      _ = ENNReal.ofReal
          (∑ a : Fin q, ∑ r ∈ I, stepMass m Ω b a r) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro a ha
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro r hr
          exact stepMass_nonneg m Ω hΩ hΩb b a r
        · intro a ha
          exact Finset.sum_nonneg (fun r hr => stepMass_nonneg m Ω hΩ hΩb b a r)
      _ = 1 := by rw [stepMass_total m Ω hΩ b]; norm_num
  exact PMF.ofFinset f ((Finset.univ : Finset (Fin q)).product I) hsum (by
    intro p hp
    have hr : p.2 ∉ I := by
      intro h
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
    simp [f, hr])

theorem stepPMF_apply {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b a : Fin q) (r : ℤ)
    (hr : r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ)) :
    stepPMF m Ω hΩ hΩb b (a,r) = ENNReal.ofReal (stepMass m Ω b a r) := by
  change (if r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then
    ENNReal.ofReal (stepMass m Ω b a r) else 0) = _
  simp [hr]

theorem stepPMF_outside {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b a : Fin q) (r : ℤ)
    (hr : r ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)) :
    stepPMF m Ω hΩ hΩb b (a,r) = 0 := by
  change (if r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then
    ENNReal.ofReal (stepMass m Ω b a r) else 0) = 0
  simp [hr]

/-- The Fourier transform of the genuine one-step PMF is exactly the
uniformized tilted transition matrix entry. -/
theorem stepPMF_fourier {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b a : Fin q) (z : ℂ) :
    ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (((stepPMF m Ω hΩ hΩb b (a,r)).toReal : ℝ) : ℂ) * z ^ r =
      ((1 : Matrix (Fin q) (Fin q) ℂ) +
        (Ω⁻¹ : ℂ) • m.tilted z) a b := by
  calc
    (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      (((stepPMF m Ω hΩ hΩb b (a,r)).toReal : ℝ) : ℂ) * z ^ r) =
      ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        (stepMass m Ω b a r : ℂ) * z ^ r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [stepPMF_apply m Ω hΩ hΩb b a r hr,
        ENNReal.toReal_ofReal (stepMass_nonneg m Ω hΩ hΩb b a r)]
    _ = _ := stepMass_fourier m Ω hΩ b a z

/-- The actual normalized initial hidden-state law. -/
def initialPMF {q R : ℕ} (m : Model q R) : PMF (Fin q) :=
  PMF.ofFintype (fun b => ENNReal.ofReal (m.preparation b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => m.preparation_nonneg b)]
    rw [m.preparation_sum]
    norm_num)

theorem initialPMF_apply {q R : ℕ} (m : Model q R) (b : Fin q) :
    initialPMF m b = ENNReal.ofReal (m.preparation b) := rfl

/-- A genuine discrete transition on displacement and hidden state. -/
def uniformizedStep {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (s : ℤ × Fin q) : PMF (ℤ × Fin q) :=
  (stepPMF m Ω hΩ hΩb s.2).map (fun ar => (s.1 + ar.2, ar.1))

/-- Actual probability law of the position and hidden state after k
uniformization ticks, with one initial preparation and no reset. -/
def tickStateLaw {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) :
    ℕ → PMF (ℤ × Fin q)
  | 0 => (initialPMF m).map (fun b => (0,b))
  | k + 1 => (tickStateLaw m Ω hΩ hΩb k).bind
      (uniformizedStep m Ω hΩ hΩb)

/-- The one-time displacement law obtained by a Poisson number of
uniformized jumps. This is a PMF by construction for every finite model and
arbitrary normalized one-time preparation. -/
def poissonizedDisplacementLaw {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) : PMF ℤ := by
  let rate : NNReal := ⟨Ω, hΩ.le⟩
  letI : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.poissonMeasure rate) := inferInstance
  exact ((ProbabilityTheory.poissonMeasure rate).toPMF).bind
    (fun k => (tickStateLaw m Ω hΩ hΩb k).map Prod.fst)

/-- A uniformization rate that strictly exceeds each exit rate, obtained by adding one to their
sum. -/
def physicalUniformRate {q R : ℕ} (m : Model q R) : ℝ :=
  1 + ∑ b : Fin q, m.exitRate b

theorem physicalUniformRate_pos {q R : ℕ} (m : Model q R) :
    0 < physicalUniformRate m := by
  have hexit_nonneg (b : Fin q) : 0 ≤ m.exitRate b := by
    unfold Model.exitRate
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro r hr
    exact m.rates_nonneg a b r
  unfold physicalUniformRate
  have hsum : 0 ≤ ∑ b : Fin q, m.exitRate b :=
    Finset.sum_nonneg (fun b hb => hexit_nonneg b)
  linarith

theorem physicalUniformRate_exit_le {q R : ℕ} (m : Model q R)
    (b : Fin q) : m.exitRate b ≤ physicalUniformRate m := by
  have hexit_nonneg (a : Fin q) : 0 ≤ m.exitRate a := by
    unfold Model.exitRate
    apply Finset.sum_nonneg
    intro c hc
    apply Finset.sum_nonneg
    intro r hr
    exact m.rates_nonneg c a r
  have hle : m.exitRate b ≤ ∑ a : Fin q, m.exitRate a :=
    Finset.single_le_sum (fun a ha => hexit_nonneg a) (Finset.mem_univ b)
  unfold physicalUniformRate
  linarith

/-- A genuine one-time displacement PMF for the literal finite marked rates,
with no common rate cap. Fourier identification with the matrix exponential
is an additional theorem, not part of this construction. -/
def physicalDisplacementLaw {q R : ℕ} (m : Model q R) : PMF ℤ :=
  poissonizedDisplacementLaw m (physicalUniformRate m)
    (physicalUniformRate_pos m) (physicalUniformRate_exit_le m)


end C153.PhysicalEndpointLaw
