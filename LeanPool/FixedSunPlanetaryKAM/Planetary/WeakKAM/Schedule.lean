/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.WeakKAM.Data

/-! # Part 11a, weak-KAM schedule

The constants of the geometric schedule (`schedule-consts`, `schedule-ratios`), the geometric
recursion (`geom-recursion`), the schedule record `SelectionSchedule` and its scalar sequences
(`schedule`), and the raw chain carrier `SelectionChain` with the shell and retained-set
definitions and the two prefix predicates `SelectionExtensionChain` / `SelectionFiniteChain`
(`sec-retained#data`). No inequality about the schedule is assumed in any definition.
-/

@[expose] public noncomputable section
open Set Real MeasureTheory Filter Function
open scoped BigOperators Topology
namespace KAM.Planetary
open KAM KAM.Kepler
variable {n μ : ℕ} {t C₁ τ : ℝ}

/-- Upstream p11a2 formula, not an invented Fourier representation. -/
def selectionCN (n : ℕ) : ℝ :=
  2 * (1 + 1 / π) * (3 * n / (Real.exp 1 * π)) ^ (n - 1)
/-- Exponential Fourier-tail bound for the cutoff and strip loss. -/
def selectionCutoffError (n : ℕ) (T d : ℝ) : ℝ :=
  selectionCN n * (1 + d⁻¹ ^ n) * Real.exp (-π * T * d)
/-- Exponent chosen to dominate the growth of the cutoff and derivative losses. -/
def selectionExponent (n μ : ℕ) (τ : ℝ) : ℝ := 2 * (τ + 1) * (μ + 1) + n + 4
/-- Geometric decay ratio for the perturbation bounds. -/
def selectionVarpi (n μ : ℕ) (τ : ℝ) : ℝ := (2 : ℝ) ^ (-2 * selectionExponent n μ τ)
/-- Geometric decay ratio for the phase displacement widths. -/
def selectionQ (n μ : ℕ) (τ : ℝ) : ℝ := Real.sqrt (selectionVarpi n μ τ) / 4
/-- Geometric decay ratio for the bounds on successive corrections. -/
def selectionVarrho (n μ : ℕ) (τ : ℝ) : ℝ := selectionVarpi n μ τ / selectionQ n μ τ
/-- Dimension-dependent coefficient in the bound on the normal-form correction. -/
def selectionCQ (n : ℕ) : ℝ := 18 * n * (4 * n + 5)
/-- Four geometric constants that control the induction for the selection schedule. -/
def selectionG (n μ : ℕ) (τ : ℝ) : Fin 4 → ℝ :=
  let v := selectionVarrho n μ τ
  ![v * (2 : ℝ) ^ τ * 2 ^ (n + 1), v * (2 : ℝ) ^ (τ + 1),
    v * (2 : ℝ) ^ ((τ + 1) * μ), v * (2 : ℝ) ^ (2 * τ) * 2 ^ (n + 1)]
/-- The three geometric decay ratios used by the selection schedule. -/
def scheduleConsts (n μ : ℕ) (τ : ℝ) : ℝ × ℝ × ℝ :=
  (selectionVarpi n μ τ, selectionQ n μ τ, selectionVarrho n μ τ)

theorem schedule_ratios (hn : 1 ≤ n) (hμ : 1 ≤ μ) (hτ : 0 ≤ τ) :
    0 < selectionQ n μ τ ∧ selectionQ n μ τ ≤ (2 : ℝ)⁻¹ ^ 5 ∧
    2 * selectionQ n μ τ ^ 2 = selectionVarpi n μ τ / 8 ∧
    (∀ i, selectionG n μ τ i ≤ (2 : ℝ)⁻¹ ^ 5) ∧
    selectionVarrho n μ τ ≤ (2 : ℝ) ^ (-(τ + 1)) / 32 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ' : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
  have hE : 4 * τ + n + 8 ≤ selectionExponent n μ τ := by
    unfold selectionExponent
    nlinarith [mul_nonneg hτ (sub_nonneg.2 hμ')]
  have hE3 : (τ + 1) * μ + 7 ≤ selectionExponent n μ τ := by
    unfold selectionExponent
    nlinarith [mul_nonneg hτ (sub_nonneg.2 hμ')]
  set E := selectionExponent n μ τ with hEdef
  set u : ℝ := (2 : ℝ) ^ (-E) with hu
  have hu0 : 0 < u := by positivity
  have hvarpi : selectionVarpi n μ τ = u ^ 2 := by
    unfold selectionVarpi
    rw [← hEdef, hu, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hQ : selectionQ n μ τ = u / 4 := by
    unfold selectionQ
    rw [hvarpi, Real.sqrt_sq hu0.le]
  have hrho : selectionVarrho n μ τ = 4 * u := by
    unfold selectionVarrho
    rw [hvarpi, hQ]
    field_simp
  have two_le : ∀ x : ℝ, x ≤ -5 → (2 : ℝ) ^ x ≤ (2 : ℝ)⁻¹ ^ 5 := by
    intro x hx
    calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (-5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
      _ = (2 : ℝ)⁻¹ ^ 5 := by
          rw [Real.rpow_neg (by norm_num)]
          norm_num
  have four : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hpow : ∀ x y : ℝ, (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (x + y) := fun x y =>
    (Real.rpow_add (by norm_num) x y).symm
  have hnat : ∀ m : ℕ, (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := fun m => (Real.rpow_natCast 2 m).symm
  have hfour_u : ∀ y : ℝ, 4 * u * (2 : ℝ) ^ y = (2 : ℝ) ^ (2 - E + y) := by
    intro y
    rw [four, hu, hpow, hpow]
    congr 1
  refine ⟨hQ ▸ by positivity, ?_, ?_, ?_, ?_⟩
  · rw [hQ]
    have : u / 4 = (2 : ℝ) ^ (-E - 2) := by
      rw [hu, show -E - 2 = -E + (-2) from by ring, ← hpow, Real.rpow_neg (by norm_num)]
      norm_num
      ring
    rw [this]
    exact two_le _ (by linarith)
  · rw [hQ, hvarpi]
    ring
  · intro i
    unfold selectionG
    simp only [hrho]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [hnat, hfour_u, hpow]
      exact two_le _ (by push_cast; linarith)
    · simp only [Fin.mk_one, Matrix.cons_val_one]
      rw [hfour_u]
      exact two_le _ (by linarith)
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hfour_u]
      exact two_le _ (by linarith)
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [hnat, hfour_u, hpow]
      exact two_le _ (by push_cast; linarith)
  · rw [hrho]
    have h1 : 4 * u = (2 : ℝ) ^ (2 - E) := by
      simpa using hfour_u 0
    have h2 : (2 : ℝ) ^ (-(τ + 1)) / 32 = (2 : ℝ) ^ (-(τ + 1) + (-5)) := by
      rw [← hpow, Real.rpow_neg (by norm_num)]
      norm_num
      ring
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem geom_recursion {v c P p : ℝ} (hv : 0 < v) (_hv1 : v < 1)
    (_hc0 : 0 ≤ c) (hc : c ≤ 3 * v / 8) (hP : 0 < P) (hp : 0 < p)
    (hpv : p * v ≤ 1) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hzero : P * x 0 ≤ v / 2)
    (hrec : ∀ j, x (j + 1) ≤ x j * (c + P * p ^ j * x j)) :
    ∀ j, x j ≤ x 0 * v ^ j ∧ P * p ^ j * x j ≤ v / 2 ∧
      x (j + 1) ≤ 7 * v * x j / 8 := by
  have hpv0 : 0 ≤ p * v := by positivity
  have aux : ∀ j, x j ≤ x 0 * v ^ j → P * p ^ j * x j ≤ v / 2 := by
    intro j hj
    have h1 : (p * v) ^ j ≤ 1 := pow_le_one₀ hpv0 hpv
    calc P * p ^ j * x j ≤ P * p ^ j * (x 0 * v ^ j) := by gcongr
      _ = P * x 0 * (p * v) ^ j := by rw [mul_pow]; ring
      _ ≤ P * x 0 * 1 := by gcongr; exact mul_nonneg hP.le (hx 0)
      _ ≤ v / 2 := by simpa using hzero
  have step : ∀ j, x j ≤ x 0 * v ^ j → x (j + 1) ≤ 7 * v * x j / 8 := by
    intro j hj
    have h2 := aux j hj
    calc x (j + 1) ≤ x j * (c + P * p ^ j * x j) := hrec j
      _ ≤ x j * (3 * v / 8 + v / 2) := by gcongr; exact hx j
      _ = 7 * v * x j / 8 := by ring
  have ind : ∀ j, x j ≤ x 0 * v ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j ih
      calc x (j + 1) ≤ 7 * v * x j / 8 := this
        _ ≤ v * x j := by nlinarith [hx j]
        _ ≤ v * (x 0 * v ^ j) := by gcongr
        _ = x 0 * v ^ (j + 1) := by ring
  exact fun j => ⟨ind j, aux j (ind j), step j (ind j)⟩

/-- Formula inputs; no inequalities or iteration conclusions are hidden here. -/
structure SelectionSchedule (n : ℕ) where
  /-- Finite-type derivative order determining the decay ratios. -/
  μ : ℕ
  /-- Diophantine exponent determining the divisor and parameter widths. -/
  τ : ℝ
  /-- Initial coefficient in the lower bound on the divisors. -/
  γ : ℝ
  /-- Initial analytic angle width before the iterative strip losses. -/
  strip : ℝ
  /-- Initial Fourier mode cutoff. -/
  T₀ : ℝ
  /-- Initial width of the complex parameter neighbourhood. -/
  t₀ : ℝ
  /-- Initial width of the phase displacement domain. -/
  s₀ : ℝ
  /-- Initial upper bound on the perturbation. -/
  ε₀ : ℝ

/-- Fourier cutoff at the indicated iteration. -/
def selectionT (a : SelectionSchedule n) (j : ℕ) : ℝ := a.T₀ * 2 ^ j
/-- Small-divisor lower bound at the current cutoff. -/
def selectionD (a : SelectionSchedule n) (j : ℕ) : ℝ := a.γ * selectionT a j ^ (-a.τ)
/-- Complex parameter width available at the indicated step. -/
def selectiont (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  a.t₀ * (2 : ℝ) ^ (-(a.τ + 1) * j)
/-- Upper bound on the remainder at the indicated step. -/
def selectionε (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  a.ε₀ * selectionVarpi n a.μ a.τ ^ j
/-- Width of the phase displacement domain at the indicated step. -/
def selections (a : SelectionSchedule n) (j : ℕ) : ℝ := a.s₀ * selectionQ n a.μ a.τ ^ j
/-- Geometric angle-strip loss allocated to the current step. -/
def selectionσ (a : SelectionSchedule n) (j : ℕ) : ℝ := a.strip / 24 * (2 : ℝ)⁻¹ ^ j
/-- Angle-strip loss that controls the Fourier truncation error. -/
def selectiond (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  (Real.log (16 * selectionCN n / selectionVarpi n a.μ a.τ) +
    n * Real.log (π * selectionT a j)) / (π * selectionT a j)
/-- Remaining angle-strip width after all earlier losses. -/
def selectionr (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  a.strip - ∑ i ∈ Finset.range j, (selectiond a i + 3 * selectionσ a i)
/-- Size bound for the correction at the indicated step. -/
def selectionell (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  2 * selectionε a j / selections a j
/-- Sum of the correction bounds from the indicated step onward. -/
def selectionTail (a : SelectionSchedule n) (m : ℕ) : ℝ := ∑' j, selectionell a (j + m)
/-- The stepwise bound in the quantitative normal-form estimates. -/
def selectionQsharp (a : SelectionSchedule n) (j : ℕ) : ℝ :=
  selectionCQ n * (2 / selectionσ a j) ^ n * selectionε a j /
    (π * selectionD a j * selections a j * selectionσ a j)
/-- Initial scale factor in the bound on the quantitative correction. -/
def selectionQ₀ (a : SelectionSchedule n) : ℝ :=
  selectionCQ n * 2 ^ n * a.T₀ ^ a.τ * (a.ε₀ / a.s₀) /
    (π * a.γ * (a.strip / 24) ^ (n + 1))
/-- The indexed schedule of strip losses, cutoffs, and remainder bounds. -/
def schedule (a : SelectionSchedule n) := a

/-- Chain carrier is raw data; all chain properties are returned by the construction. -/
structure SelectionChain (n : ℕ) where
  /-- Nested compact sets of parameters retained at successive stages. -/
  K : ℕ → Set (SelectionR n)
  /-- Frequency correction as a function of the action at each step. -/
  Δω : ℕ → SelectionC n → SelectionC n
  /-- Energy correction as a function of the action at each step. -/
  Δh : ℕ → SelectionC n → ℂ
  /-- Coordinate change produced at each step. -/
  X : ℕ → SelectionC n → SelectionPhaseC n → SelectionPhaseC n
  /-- Hamiltonian remainder on the phase and parameter domain at each step. -/
  R : ℕ → SelectionPoint n → ℂ

/-- Initial frequencies plus the corrections from all completed steps. -/
def selectionFrequency (d : SelectionData n) (c : SelectionChain n)
    (j : ℕ) (b : SelectionC n) : SelectionC n :=
  (fun i => fderiv ℂ d.h b (Pi.single i 1)) + ∑ i ∈ Finset.range j, c.Δω i b
/-- Sum of the constant energy corrections from the completed steps. -/
def selectionEnergy (c : SelectionChain n) (j : ℕ) (b : SelectionC n) : ℂ :=
  ∑ i ∈ Finset.range j, c.Δh i b
/-- Composition of the coordinate changes through the indicated step. -/
def selectionCompose (c : SelectionChain n) (b : SelectionC n) : ℕ →
    SelectionPhaseC n → SelectionPhaseC n
  | 0 => id
  | j + 1 => selectionCompose c b j ∘ c.X j b

/-- Sum of the absolute values of an integer Fourier mode's coordinates. -/
def selectionModeLength (k : Fin n → ℤ) : ℝ := ∑ i, |(k i : ℝ)|
/-- Nonzero modes newly covered by the cutoff at the indicated step. -/
def selectionShell (a : SelectionSchedule n) (j : ℕ) : Set (Fin n → ℤ) :=
  {k | 0 < selectionModeLength k ∧ selectionModeLength k ≤ selectionT a j ∧
    (j = 0 ∨ selectionT a (j - 1) < selectionModeLength k)}
/-- Explicit representative of the unique shell index for nonzero modes and T0≥1. -/
def selectionModeStage (a : SelectionSchedule n) (k : Fin n → ℤ) : ℕ :=
  ⌈Real.log (selectionModeLength k / a.T₀) / Real.log 2⌉₊
/-- Real frequency map with extended corrections through the given step. -/
def selectionExtendedFrequency (d : SelectionData n) (c : SelectionChain n)
    (χ : ℕ → SelectionR n → ℝ) (ν : ℕ) (y : SelectionR n) : SelectionR n :=
  frequencyMap d.h y + ∑ j ∈ Finset.range ν,
    χ j y • selectionRe (c.Δω j (selectionReal y))

/-- Action parameters meeting the nonresonance conditions imposed through this step. -/
def selectionRetained (a : SelectionSchedule n) (d : SelectionData n)
    (c : SelectionChain n) (j : ℕ) : Set (SelectionR n) :=
  {b ∈ c.K j | ∀ k ∈ selectionShell a j,
    2 * a.γ / selectionModeLength k ^ a.τ ≤
      ‖∑ i, (k i : ℂ) * selectionFrequency d c j (selectionReal b) i‖}
/-- Analytic nested-prefix premises of finite-extension; no resonance tests are required. -/
structure SelectionExtensionChain (d : SelectionData n) (a : SelectionSchedule n)
    (c : SelectionChain n) (ν : ℕ) : Prop where
  initial : c.K 0 = d.K
  compact : ∀ j ≤ ν, IsCompact (c.K j)
  nonempty : ∀ j ≤ ν, (c.K j).Nonempty
  nested : ∀ j < ν, c.K (j + 1) ⊆ c.K j
  holomorphic : ∀ j < ν, DifferentiableOn ℂ (c.Δω j) (actionNbhd (c.K j) (selectiont a j))
  real : ∀ j < ν, ∀ b : SelectionR n,
    selectionReal b ∈ actionNbhd (c.K j) (selectiont a j) →
    c.Δω j (selectionReal b) = selectionReal (selectionRe (c.Δω j (selectionReal b)))
  bound : ∀ j < ν, ∀ b ∈ actionNbhd (c.K j) (selectiont a j),
    ‖c.Δω j b‖ ≤ selectionell a j

/-- Retained prefixes additionally satisfy the shell tests used by divisor and measure estimates.
The generated `toSelectionExtensionChain` projection supplies finite-extension's weaker input. -/
structure SelectionFiniteChain (d : SelectionData n) (a : SelectionSchedule n)
    (c : SelectionChain n) (ν : ℕ) : Prop extends SelectionExtensionChain d a c ν where
  retained : ∀ j < ν, c.K (j + 1) = selectionRetained a d c j

/-- Data witnessing the action retention estimates for the selection chain. -/
def secRetainedData (c : SelectionChain n) := c

end KAM.Planetary
