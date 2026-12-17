/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell
meta import LeanPoolLinters.Challenge

/-! # Inverse-radius prediction and the two-adic opposite-panel risk law -/

challenge_pair

open C202

open Filter MeasureTheory U1.N5
open scoped Topology PadicInt Asymptotics

/-- The finite heat cylinders converge and the unconditioned periodic Gibbs spin cylinders
have the selected ground-plus-thermal local law for the actual Hamiltonian. -/
public theorem problem_selectedPhysicalLaw :
    ∀ {W : Type*} [Fintype W] (J β : ℝ)
      (_hs : 629856 * Real.exp (-2 * β * J) < 1) (q : W → Site) (v : W → Bit)
      (O : Finset Site) (b : ↥O → Bit),
      let u := Real.exp (-2 * β * J)
      Tendsto (thermalExpectation u q fun y => if y = v then 1 else 0) atTop (𝓝 (heat u q v)) ∧
        Tendsto (fun j => gibbsCylinder (period j) J β O b) atTop
          (𝓝 (selectedSpinCylinder u O b)) :=
  _root_.C202.selectedPhysicalLaw

/-- Explicit weak-channel converse for the physical shell-only Bayes decision. -/
public theorem problem_weakPrediction :
    ∀ (r : ℕ) (u δ : ℝ) (_hu : 0 ≤ u)
      (_hs : 629856 * u < 1)
      (_hδ₀ : 0 ≤ δ) (_hδ₁ : δ ≤ 1) {a₀ : ℝ} (_ha : biasScale r (δ ^ 2) ≤ a₀) (_ha₁ : a₀ < 1),
      0 ≤ 1 / 2 - bayesRisk (r + 1) u δ ∧
        1 / 2 - bayesRisk (r + 1) u δ ≤ Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2 :=
  _root_.C202.weakPrediction

/-- The actual shell-only risk tends to chance and the heat-retaining joint law smooths. -/
public theorem problem_weakLimits :
    ∀ (u : ℝ) (_hu : 0 ≤ u) (_hs : 629856 * u < 1)
      (δ : ℕ → ℝ) (_hδ₀ : ∀ r, 0 ≤ δ r) (_hδ₁ : ∀ r, δ r ≤ 1)
      {a₀ : ℝ} (_ha₀ : 0 ≤ a₀) (_ha₁ : a₀ < 1)
      (_ha : ∀ᶠ r in atTop, biasScale r ((δ r) ^ 2) ≤ a₀),
      Tendsto (fun r => bayesRisk (r + 1) u (δ r)) atTop (𝓝 (1 / 2 : ℝ)) ∧
        Tendsto (fun r => jointPearson (r + 1) u (δ r)) atTop (𝓝 0) :=
  _root_.C202.weakLimits

/-- For every physical heat pattern the conditional target-and-shell divergence is the same. -/
public theorem problem_conditionalPatternIndependence :
    ∀ (r : ℕ) (δ : ℝ) (_hδ : |δ| ≤ 1)
      (τ₁ τ₂ : Phase (r + 1)),
      conditionalPearson (r + 1) δ τ₁ = conditionalPearson (r + 1) δ τ₂ :=
  _root_.C202.conditionalPatternIndependence

/-- Matching strong-channel limit and achievability by a decision on the open negative face. -/
public theorem problem_strongPrediction :
    ∀ (u B : ℝ) (_hu : 0 ≤ u) (_hs : 629856 * u < 1)
      (_hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (_hB : 131072 ≤ B)
      (δ : ℕ → ℝ) (_hδ₀ : ∀ R, 0 ≤ δ R) (_hδ₁ : ∀ R, δ R ≤ 1)
      (_hScale : ∀ᶠ R : ℕ in atTop, 52428800 ≤ (δ R) ^ 2 * (R : ℝ)),
      Tendsto (fun R => bayesRisk R u (δ R)) atTop (𝓝 ((1 - magnetization u) / 2)) ∧
        ∃ D : ∀ R, OpenFaceWord R → Bit,
          Tendsto (fun R => decisionRisk R u (δ R) (D R ∘ observeOpenFace R)) atTop
            (𝓝 ((1 - magnetization u) / 2)) :=
  _root_.C202.strongPrediction

/-- The least admissible squared bias is attained and bounded above and below at inverse radius. -/
public theorem problem_inverseRadiusThreshold :
    ∀ (u B : ℝ) (_hu : 0 ≤ u) (_hs : 629856 * u < 1)
      (_hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (_hB : 131072 ≤ B)
      {e : ℝ} (_heq : (1 - magnetization u) / 2 < e) (_he : e < 1 / 2),
      (∀ᶠ r : ℕ in atTop, ∃ α : ℝ, IsLeast (admissible (r + 1) u e) α ∧
        (1 / (1152 * Real.exp 1)) / ((r : ℝ) + 1) ≤ α ∧ α ≤ 52428800 / ((r : ℝ) + 1)) ∧
      (fun r : ℕ => sInf (admissible (r + 1) u e)) =Θ[atTop] (fun r : ℕ => 1 / ((r : ℝ) + 1)) :=
  _root_.C202.inverseRadiusThreshold

/-- The actual two opposite z-panels at fixed detector bias have one continuous
two-adic risk profile, whose normalized Haar pushforward is the singular weak limit
of the empirical laws. The same profile determines the minimizing germ. -/
public theorem problem_oppositePanelProfileLaw :
    ∀ (u δ : ℝ) (_hu : 0 ≤ u) (_hs : 629856 * u < 1)
      (_hδ₀ : 0 < δ) (_hδ₁ : δ < 1),
      ∃ f : ℤ_[2] → ℝ,
        let q := (1 - magnetization u) / 2
        let μ : ProbabilityMeasure ℝ := dyadicHaarProbability.map f
        Continuous f ∧
        (∀ a, f a ∈ Set.Icc q (1 / 2)) ∧ f 0 = q ∧ (∀ a ≠ 0, q < f a) ∧
        (∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (a b : ℤ_[2]),
          PadicInt.toZModPow s a = PadicInt.toZModPow s b →
          |f a - f b| ≤ C / ((2 : ℝ) ^ s) ^ (k + 1)) ∧
        Tendsto (fun R : ℕ => oppositePanelRisk R u δ - f (R : ℤ_[2])) atTop (𝓝 0) ∧
        Tendsto (radiusEmpiricalMeasure (fun R => oppositePanelRisk R u δ)) atTop (𝓝 μ) ∧
        (μ : Measure ℝ).support = Set.range f ∧ (Set.range f).Infinite ∧
        upperBoxDimension (Set.range f) = 0 ∧ volume (Set.range f) = 0 ∧
        (μ : Measure ℝ) ⟂ₘ (volume : Measure ℝ) ∧
        q ∈ (μ : Measure ℝ).support ∧ (μ : Measure ℝ) {q} = 0 ∧
        (∀ R : ℕ → ℕ, Tendsto R atTop atTop →
          (Tendsto (fun n => oppositePanelRisk (R n) u δ) atTop (𝓝 q) ↔
            Tendsto (fun n => (2 : ℕ) ^ multiplicity 2 (R n)) atTop atTop)) :=
  _root_.C202.oppositePanelProfileLaw
